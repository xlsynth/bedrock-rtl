-- SPDX-License-Identifier: Apache-2.0

import Lean.Elab.Command

/- Pure Lean cofactor search. A failed bound never returns an equivalence result.
   The certificate theorem quantifies over all assignments, irrespective of search order. -/

namespace Symbolic

inductive T where
  | const : Bool → T
  | var : Nat → T
  | branch : T → T → T → T
  deriving Inhabited
-- The kernel need only reduce Boolean comparisons, even for large carry trees.
def equalTree : T → T → Bool
  | .const a, .const b => a == b
  | .var i, .var j => i == j
  | .branch g t f, .branch c x y => equalTree g c && equalTree t x && equalTree f y
  | _, _ => false

theorem equalTree_iff (a b : T) : equalTree a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [equalTree, Bool.and_eq_true, and_assoc]

instance : DecidableEq T := fun a b =>
  if h : equalTree a b = true then isTrue ((equalTree_iff a b).mp h)
  else isFalse (fun e => h ((equalTree_iff a b).mpr e))

abbrev Env := Nat → Bool

abbrev Word := List T

def eval (e : Env) : T → Bool
  | .const b => b
  | .var i => e i
  | .branch c t f => if eval e c then eval e t else eval e f

def rawMux (c t f : T) : T :=
  match c with
  | .const b => if b then t else f
  | _ => if t = f then t else .branch c t f

theorem evRaw (e : Env) (c t f : T) :
    eval e (rawMux c t f) = (if eval e c then eval e t else eval e f) := by
  cases c with
  | const b => cases b <;> rfl
  | var i => by_cases h : t = f <;> simp [rawMux,h,eval]
  | branch c u v => by_cases h : t = f <;> simp [rawMux,h,eval]

def directMux (c t f : T) : T :=
  match t, f with
  | .const true, .const false => c
  | _, _ => rawMux c t f

theorem evDirect (e : Env) (c t f : T) :
    eval e (directMux c t f) = (if eval e c then eval e t else eval e f) := by
  unfold directMux
  split
  · cases eval e c <;> rfl
  · exact evRaw _ _ _ _

def mux (c t f : T) : T :=
  match c with
  | .branch g (.const false) (.const true) => directMux g f t
  | _ => directMux c t f

theorem evMux (e : Env) (c t f : T) :
    eval e (mux c t f) = (if eval e c then eval e t else eval e f) := by
  unfold mux
  split
  · rename_i g
    rw [evDirect]
    simp only [eval]
    by_cases h : eval e g = true <;> simp [h]
  · exact evDirect _ _ _ _

def lazyMux (c : T) (yes no : Unit → T) : T :=
  match c with
  | .const b => if b then yes () else no ()
  | _ => mux c (yes ()) (no ())

theorem evLazy (e : Env) (c : T) (t f : Unit → T) :
    eval e (lazyMux c t f) = (if eval e c then eval e (t ()) else eval e (f ())) := by
  cases c with
  | const b => cases b <;> rfl
  | var i => simp only [lazyMux, evMux]
  | branch c x y => simp only [lazyMux, evMux]

def force (i : Nat) (b : Bool) : T → T
  | .const v => .const v
  | .var j => if i = j then .const b else .var j
  | .branch c t f => lazyMux (force i b c) (fun _ => force i b t) (fun _ => force i b f)

theorem evForce (e : Env) (i : Nat) (v : T) : eval e (force i (e i) v) = eval e v := by
  induction v with
  | const => rfl
  | var j => by_cases h : i = j <;> simp [force,h,eval]
  | branch c t f hc ht hf => simp only [force,evLazy,hc,ht,hf,eval]

def key : T → Nat
  | .const _ => 0
  | .var i => i
  | .branch c _ _ => key c

def splitAtBit (a b : T) := match a with
  | .const _ => key b
  | _ => key a

def isFixed : T → Bool
  | .const _ => true
  | _ => false

def combine (i : Nat) (lo : Option Nat) (hi : Unit → Option Nat) : Option Nat :=
  match lo with
  | some x => some x
  | none => (hi ()).map (fun x => x ||| 2^i)

theorem combine_none (i : Nat) (lo : Option Nat) (hi : Unit → Option Nat)
    (h : combine i lo hi = none) : lo = none ∧ hi () = none := by
  cases lo with
  | some => simp [combine] at h
  | none =>
    cases hh : hi () with
    | none => exact ⟨rfl,rfl⟩
    | some => simp [combine,hh] at h

-- Only none certifies equivalence. Exhausting the bound leaves a nontrivial pair open.
def splitCheck : Nat → T → T → Option Nat
  | 0, a, b => if a = b then none else some 0
  | fuel+1, a, b =>
    if a = b then none else
    if isFixed a && isFixed b then some 0 else
    let i := splitAtBit a b
    combine i (splitCheck fuel (force i false a) (force i false b))
      (fun _ => splitCheck fuel (force i true a) (force i true b))

theorem soundBit (fuel : Nat) (a b : T) (h : splitCheck fuel a b = none) :
    ∀ e, eval e a = eval e b := by
  induction fuel generalizing a b with
  | zero =>
    by_cases he : a = b
    · subst b; exact fun _ => rfl
    · simp [splitCheck,he] at h
  | succ fuel ih =>
    intro e
    by_cases he : a = b
    · subst b; rfl
    rw [splitCheck,ite_eq_right he] at h
    split at h
    · contradiction
    have hl := combine_none _ _ _ h
    have both : ∀ v, splitCheck fuel (force (splitAtBit a b) v a) (force (splitAtBit a b) v b) = none := by
      intro v; cases v
      · exact hl.1
      · exact hl.2
    have s := ih _ _ (both (e (splitAtBit a b))) e
    simpa only [evForce] using s

-- A common guard can be treated as an independent Boolean when proving equality.
-- If that stronger test fails, search still splits actual input bits.
def cofactor (guard : T) (v : Bool) : T → T
  | .const b => .const b
  | .var j => if guard = .var j then .const v else .var j
  | .branch c t f =>
    if guard = .branch c t f then .const v else
    lazyMux (cofactor guard v c) (fun _ => cofactor guard v t) (fun _ => cofactor guard v f)

theorem evCofactor (e : Env) (g a : T) : eval e (cofactor g (eval e g) a) = eval e a := by
  induction a with
  | const => rfl
  | var j => by_cases h : g = .var j <;> simp [cofactor,h,eval]
  | branch c t f hc ht hf =>
    rw [cofactor]
    by_cases h : g = .branch c t f
    · rw [ite_eq_left h, h]; rfl
    · simp only [ite_eq_right h,evLazy,hc,ht,hf,eval]

def firstCond : T → T
  | .branch c _ _ => c
  | a => a

def quick : Nat → T → T → Bool
  | 0, a, b => decide (a = b)
  | n+1, a, b =>
    if a = b then true else
    let g := if isFixed a then firstCond b else firstCond a
    quick n (cofactor g false a) (cofactor g false b) &&
    quick n (cofactor g true a) (cofactor g true b)

theorem quickSound (n : Nat) (a b : T) (h : quick n a b = true) :
    ∀ e, eval e a = eval e b := by
  induction n generalizing a b with
  | zero =>
    have equal : a = b := by simpa [quick] using h
    subst b; exact fun _ => rfl
  | succ n ih =>
    intro e
    by_cases eq : a = b
    · subst b; rfl
    simp only [quick,ite_eq_right eq,Bool.and_eq_true] at h
    let g := if isFixed a then firstCond b else firstCond a
    have both : ∀ v, quick n (cofactor g v a) (cofactor g v b) = true := by
      intro v; cases v
      · exact h.1
      · exact h.2
    simpa only [evCofactor] using ih _ _ (both (eval e g)) e

def inputs (start n : Nat) : Word := (List.range n).map fun i => .var (start+i)

def inv (a : T) := mux a (.const false) (.const true)

def band (a b : T) := match b with
  | .const true => a
  | .const false => T.const false
  | _ => mux a b (.const false)

def bxor (a b : T) := mux a (inv b) b

def ltBits : Word → Word → T
  | a::as', b::bs => mux (bxor a b) b (ltBits as' bs)
  | _,_ => .const false

def lt (a b : Word) := ltBits a.reverse b.reverse

def values (e : Env) (xs : Word) := xs.map (eval e)

def constant (n x : Nat) : Word := (List.range n).map fun i => .const (x.testBit i)

def bor (a b : T) := match b with
  | .const false => a
  | .const true => T.const true
  | _ => mux a (.const true) b

def atBit (a : Word) (i : Nat := 0) := a[i]?.getD (.const false)

def select (c : T) (t f : Word) := List.zipWith (mux c) t f

def gate (c : T) (t : Word) := t.map (band c)

def slice (a : Word) (o n : Nat) := (a.drop o).take n

theorem viewAppend (e : Env) (a b : Word) :
    values e (a ++ b) = values e a ++ values e b := by simp [values]

theorem viewTake (e : Env) (a : Word) (n : Nat) :
    values e (a.take n) = (values e a).take n := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | cons v xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (List.cons (eval e v)) (ih n)

theorem viewDrop (e : Env) (a : Word) (n : Nat) :
    values e (a.drop n) = (values e a).drop n := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | cons v xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem viewSlice (e : Env) (a : Word) (o n : Nat) :
    values e (slice a o n) = ((values e a).drop o).take n := by
  unfold slice
  rw [viewTake, viewDrop]

theorem joinAt (n : Nat) (a b : Word)
    (head : ∀ e, values e (a.take n) = values e (b.take n))
    (tail : ∀ e, values e (a.drop n) = values e (b.drop n)) :
    ∀ e, values e a = values e b := by
  intro e
  have ht := head e
  have hd := tail e
  rw [viewTake, viewTake] at ht
  rw [viewDrop, viewDrop] at hd
  calc
    values e a = (values e a).take n ++ (values e a).drop n := (List.take_append_drop n _).symm
    _ = (values e b).take n ++ (values e b).drop n := by rw [ht, hd]
    _ = values e b := List.take_append_drop n _

def reduction (a : Word) := a.foldr bor (.const false)

def sumAux (x y : T) (carry : T) := bor (band x y) (band carry (bxor x y))

def adder : Word → Word → T → Word
  | a::as', b::bs, c => bxor (bxor a b) c :: adder as' bs (sumAux a b c)
  | _,_,_ => []

def plus (a b : Word) := adder a b (.const false)
-- Subtraction has exactly the same low bit as addition, including one-bit counters.
def minus : Word → Word → Word
  | x::xs, y::ys => bxor x y :: adder xs (ys.map inv) (sumAux x (inv y) (.const true))
  | _, _ => []

def equalBits (a b : Word) := inv (reduction (List.zipWith bxor a b))

def sameWord (a b : Word) :=
  match a, b with
  | [cur,prev], [.const true, .const false] => band (inv prev) cur
  | _,_ => equalBits a b

-- A stage can prioritize control bits over data. Both branches must close.
def priorities : List T := []

def closeLeaf (a b : T) : Bool :=
  if quick 5 a b then true else
  if priorities.isEmpty then false else decide (splitCheck 10 a b = none)

theorem closeSound (a b : T) (h : closeLeaf a b = true) :
    ∀ e, eval e a = eval e b := by
  unfold closeLeaf at h
  split at h
  · exact quickSound 5 _ _ (by assumption)
  · split at h
    · contradiction
    · exact soundBit 10 a b (of_decide_eq_true h)

def focus : List T → T → T → Bool
  | [], a, b => closeLeaf a b
  | i::rest, a, b =>
    if a = b then true else
    let a0 := cofactor i false a
    let b0 := cofactor i false b
    let a1 := cofactor i true a
    let b1 := cofactor i true b
    focus rest a0 b0 && (decide (a0 = a1 ∧ b0 = b1) || focus rest a1 b1)

private theorem eitherTrue {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem focusSound (order : List T) (a b : T) (h : focus order a b = true) :
    ∀ e, eval e a = eval e b := by
  induction order generalizing a b with
  | nil => exact closeSound a b h
  | cons i rest ih =>
    intro e
    by_cases eq : a = b
    · subst b; rfl
    simp only [focus,ite_eq_right eq,Bool.and_eq_true] at h
    have both : ∀ v, focus rest (cofactor i v a) (cofactor i v b) = true := by
      intro v; cases v
      · exact h.1
      · rcases eitherTrue h.2 with he | done
        · have eqs := of_decide_eq_true he
          rw [← eqs.1, ← eqs.2]
          exact h.1
        · exact done
    simpa only [evCofactor] using ih _ _ (both (eval e i)) e

def compareBit (fuel : Nat) (a b : T) :=
  if focus priorities a b then none else splitCheck fuel a b

theorem compareSound (fuel : Nat) (a b : T) (h : compareBit fuel a b = none) :
    ∀ e, eval e a = eval e b := by
  unfold compareBit at h
  split at h
  · exact focusSound priorities _ _ (by assumption)
  · exact soundBit fuel _ _ h

def different (fuel : Nat) : Word → Word → Option Nat
  | [], [] => none
  | a::as', b::bs =>
    match compareBit fuel a b with
    | some x => some x
    | none => different fuel as' bs
  | _,_ => some 0

theorem sound (fuel : Nat) (a b : Word) (h : different fuel a b = none) :
    ∀ e, values e a = values e b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [different,values]
  | cons hd tl ih =>
    cases b with
    | nil => simp [different] at h
    | cons bh bt =>
      rw [different] at h
      cases hc : compareBit fuel hd bh with
      | some n => simp [hc] at h
      | none =>
        simp only [hc] at h
        intro e
        change eval e hd :: values e tl = eval e bh :: values e bt
        rw [compareSound fuel hd bh hc e, ih bt h e]

-- Public outputs, then constant initialization fields, then the complete next state.
-- Each time step supplies independent input bits, including both clocks when present.
def history (w : Word) (nin nextOffset : Nat) : List Bool → List Env → List (List Bool)
  | _, [] => []
  | state, u :: rest =>
    let y := values (fun i => if i < nin then u i else state[i-nin]?.getD false) w
    y :: history w nin nextOffset (y.drop nextOffset) rest

theorem history_eq (a b : Word) (nin nextOffset : Nat)
    (h : ∀ e, values e a = values e b) :
    ∀ state inputs, history a nin nextOffset state inputs = history b nin nextOffset state inputs := by
  intro state inputs
  induction inputs generalizing state with
  | nil => rfl
  | cons u rest ih =>
    simp only [history, h, ih]

-- Bound kernel memory by checking small slices in separate theorems.
-- The split hint affects only proof scheduling. joinAt always covers the
-- entire suffix, so a short hint cannot silently drop any result bits.
syntax "checkSlices " ident " (" term ", " term ") " num : command

open Lean in
macro_rules
  | `(command| checkSlices $name:ident ($a:term, $b:term) $width:num) => do
    let n := width.getNat
    if n ≤ 16 then
      `(command| private theorem $name : ∀ e, values e $a = values e $b := by
          exact sound 24 $a $b (by decide +kernel))
    else
      let left := mkIdent (name.getId.appendAfter "L")
      let right := mkIdent (name.getId.appendAfter "R")
      let lo := Syntax.mkNumLit (toString (n / 2))
      let hi := Syntax.mkNumLit (toString (n - n / 2))
      let l ← `(command| checkSlices $left (List.take $lo $a, List.take $lo $b) $lo)
      let r ← `(command| checkSlices $right (List.drop $lo $a, List.drop $lo $b) $hi)
      let join ← `(command| private theorem $name : ∀ e, values e $a = values e $b := by
          exact joinAt $lo $a $b $left $right)
      return mkNullNode #[l.raw, r.raw, join.raw]

end Symbolic
