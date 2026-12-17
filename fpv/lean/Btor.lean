-- SPDX-License-Identifier: Apache-2.0

import Std

/- Translate the subset of Yosys write_btor used by these five targets.
   This front end is trusted. Port labels are checked as data, never used as Lean identifiers.
   Keep each shared expression as a definition to avoid expanding fanout. -/

structure Width where
  bits : Nat
  indexBits : Nat := 0
  deriving Inhabited, BEq

structure Node where
  width : Width
  args : List Nat
  term : String
  deriving Inhabited

abbrev Nodes := Std.HashMap Nat Node

def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw <| IO.userError s!"expected a natural number, got {s}"
  return n

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

def lookup [Inhabited α] (m : Std.HashMap Nat α) (i : Nat) : IO α := do
  let some v := m[i]? | throw <| IO.userError s!"unknown BTOR2 ID {i}"
  return v

-- Words are least-significant bit first. A memory is a word in address order.
def decode (nodes : Nodes) (w : Width) (op : String) (fields : List String) : IO Node := do
  let bad := s!"invalid {op} {fields}"
  let bits := w.bits
  if op == "input" || op == "state" then return ⟨w, [], ""⟩
  if op == "const" then
    let s :: _ := fields | throw <| IO.userError bad
    check (s.length == bits && s.toList.all (fun c => c == '0' || c == '1')) bad
    let v := s.toList.foldl (fun x c => 2*x + if c == '1' then 1 else 0) 0
    return ⟨w, [], s!"constant {bits} {v}"⟩
  let arity := match op with
    | "slice" | "uext" | "not" | "redor" | "redand" => 1
    | "ite" | "write" => 3
    | _ => 2
  let args ← (fields.take arity).mapM number
  check (args.length == arity) bad
  let ws ← args.mapM fun i => do return (← lookup nodes i).width
  let a := s!"n{args[0]!}"
  let b := if arity ≥ 2 then s!"n{args[1]!}" else ""
  let c := if arity == 3 then s!"n{args[2]!}" else ""
  let wa := ws[0]!
  let out := fun s => Node.mk w args s
  match op, fields.drop arity with
  | "slice", hi :: lo :: _ =>
    let h ← number hi
    let l ← number lo
    check (h < wa.bits && h + 1 == l + bits) bad
    return out s!"slice {a} {l} {bits}"
  | "uext", size :: _ =>
    let extra ← number size
    check (wa.bits + extra == bits) bad
    return out s!"{a} ++ constant {extra} 0"
  | "concat", _ =>
    check (wa.bits + ws[1]!.bits == bits) bad
    return out s!"{b} ++ {a}"
  | "ite", _ =>
    check (wa.bits == 1 && ws[1]! == w && ws[2]! == w) bad
    return out s!"select (atBit {a}) {b} {c}"
  | "read", _ | "write", _ =>
    let iw := wa.indexBits
    check (iw > 0 && iw ≤ 10 && ws[1]!.bits == iw) bad
    let rows := 2^iw
    let dw := wa.bits / rows
    let hit := s!"(sameWord {b} (constant {iw} j))"
    let row := s!"(slice {a} (j*{dw}) {dw})"
    if op == "read" then
      check (bits == dw) bad
      return out s!"(List.range {rows}).foldl (fun result j => select {hit} {row} result) (constant {dw} 0)"
    check (w == wa && ws[2]!.bits == dw) bad
    return out s!"(List.range {rows}).flatMap (fun j => select {hit} {c} {row})"
  | "redor", _ | "redand", _ =>
    check (bits == 1) bad
    return out (if op == "redor" then s!"[reduction {a}]" else s!"[inv (reduction ({a}.map inv))]")
  | "eq", _ | "neq", _ | "ugt", _ | "ugte", _ | "ult", _ =>
    check (bits == 1 && wa == ws[1]!) bad
    return out <| match op with
      | "eq" => s!"[sameWord {a} {b}]"
      | "neq" => s!"[inv (sameWord {a} {b})]"
      | "ugt" => s!"[lt {b} {a}]"
      | "ugte" => s!"[inv (lt {a} {b})]"
      | _ => s!"[lt {a} {b}]"
  | _, _ =>
    check (ws.all (· == w)) bad
    match op with
    | "and" | "or" | "xor" => return out s!"List.zipWith b{op} {a} {b}"
    | "not" => return out s!"{a}.map inv"
    | "add" => return out s!"plus {a} {b}"
    | "sub" => return out s!"minus {a} {b}"
    | "sll" =>
      return out (s!"(List.range {bits}).foldl (fun v j => let h := min {bits} (2^j); " ++
        s!"select (atBit {b} j) ((constant h 0 ++ v).take {bits}) v) {a}")
    | _ => throw <| IO.userError s!"unsupported BTOR2 operator {op}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: lean --run Btor.lean design.btor2"
  let mut sorts : Std.HashMap Nat Width := {}
  let mut nodes : Nodes := {}
  let mut order := #[]
  let mut inputs := #[]
  let mut names : Std.HashMap Nat String := {}
  let mut states := #[]
  let mut outputs : Std.HashMap String Nat := {}
  let mut init := #[]
  let mut next : Std.HashMap Nat Nat := {}
  let mut last := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let fields := ((line.takeWhile (· != ';')).toString.splitOn " ").filter (!·.isEmpty)
    if fields.isEmpty then continue
    let id :: op :: sort :: rest := fields | throw <| IO.userError line
    let i ← number id
    check (i > last) line
    last := i
    match op, sort, rest with
    | "sort", "bitvec", [size] =>
      let bits ← number size
      check (bits > 0) line
      sorts := sorts.insert i {bits}
    | "sort", "array", [ix, elt] =>
      let index ← lookup sorts (← number ix)
      let data ← lookup sorts (← number elt)
      check (index.indexBits == 0 && data.indexBits == 0 && index.bits ≤ 10) line
      sorts := sorts.insert i ⟨data.bits * 2^index.bits, index.bits⟩
    | "output", ref, [name] =>
      let n ← number ref
      check (nodes.contains n && !outputs.contains name &&
        name.toList.all (fun c => c.isAlphanum || c == '_')) line
      outputs := outputs.insert name n
    | "init", _, q :: y :: _ | "next", _, q :: y :: _ =>
      let state ← number q
      let value ← number y
      let w ← lookup sorts (← number sort)
      check (states.contains state && (← lookup nodes state).width == w &&
        (← lookup nodes value).width == w) line
      if op == "init" then
        check ((nodes[value]!.term.startsWith "constant ") && !init.any (fun (s, _) => s == state)) line
        init := init.push (state, value)
      else
        check (!next.contains state) line
        next := next.insert state value
    | _, _, _ =>
      let w ← lookup sorts (← number sort)
      nodes := nodes.insert i (← decode nodes w op rest)
      order := order.push i
      if op == "input" then
        inputs := inputs.push i
        let name := rest.headD "?"
        check (rest.isEmpty || name.toList.all (fun c => c.isAlphanum || c == '_')) line
        names := names.insert i name
      if op == "state" then states := states.push i
  -- Pack named outputs alphabetically, initializers in file order and next
  -- values in state declaration order. Omit unused inputs, never unused state.
  let ports := outputs.toList.mergeSort (fun x y => x.1 ≤ y.1)
  let results := ports.map Prod.snd ++ init.toList.map Prod.snd
  let roots := results ++ (← states.toList.mapM (lookup next))
  check (!outputs.isEmpty && !states.isEmpty) "expected a sequential design"
  let mut live := Std.HashSet.ofList roots
  for i in order.reverse do
    if live.contains i then
      for j in nodes[i]!.args do live := live.insert j
  let mut offsets : Std.HashMap Nat Nat := {}
  let mut offset := 0
  for i in inputs.filter live.contains ++ states do
    offsets := offsets.insert i offset
    offset := offset + nodes[i]!.width.bits
  let size := fun (ids : List Nat) => ids.foldl (fun s i => s + nodes[i]!.width.bits) 0
  IO.println "import Symbolic\nopen Symbolic\nset_option maxRecDepth 60000"
  IO.println s!"def inputBits := {offset - size states.toList}\ndef nextOffset := {size results}"
  IO.println "namespace Dag"
  for i in order do
    if live.contains i then
      let n := nodes[i]!
      let rhs := if n.term.isEmpty then s!"inputs {offsets[i]!} {n.width.bits}" else n.term
      IO.println s!"def n{i} : Word := {rhs}"
  IO.println "end Dag\nopen Dag in\ndef rtl : Word :="
  IO.println ("  " ++ String.intercalate " ++ " (roots.map fun i => s!"n{i}"))
  -- Record the binding of names to bit positions independently of the equations.
  let mut ins := #[]
  for i in inputs do
    if live.contains i || names[i]! != "?" then
      let pos := if live.contains i then toString offsets[i]! else "-"
      ins := ins.push s!"{names[i]!}@{pos}/{nodes[i]!.width.bits}"
  let mut outs := #[]
  let mut pos := 0
  for (name, i) in ports do
    outs := outs.push s!"{name}@{pos}/{nodes[i]!.width.bits}"
    pos := pos + nodes[i]!.width.bits
  IO.println s!"def inputLayout := {repr (String.intercalate " " ins.toList)}"
  IO.println s!"def outputLayout := {repr (String.intercalate " " outs.toList)}"
