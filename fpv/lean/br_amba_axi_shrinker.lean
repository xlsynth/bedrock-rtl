-- SPDX-License-Identifier: Apache-2.0

import Rtl

open Symbolic

set_option linter.unusedVariables false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

#guard inputBits == 115 && nextOffset == 110

-- Each entry is name@offset/width. A dash marks an unused port and ? a free input.
#guard inputLayout ==
  "clk@-/1 narrow_arready@0/1 narrow_awready@1/1 narrow_bid@2/2 narrow_bresp@4/2 " ++
  "narrow_buser@6/1 narrow_bvalid@7/1 narrow_rdata@8/8 narrow_rid@16/2 narrow_rlast@18/1 " ++
  "narrow_rresp@19/2 narrow_ruser@21/1 narrow_rvalid@22/1 narrow_wready@23/1 rst@24/1 " ++
  "wide_araddr@25/12 wide_arburst@37/2 wide_arid@39/2 wide_arlen@41/8 wide_arprot@49/3 " ++
  "wide_arsize@52/3 wide_aruser@55/1 wide_arvalid@56/1 wide_awaddr@57/12 wide_awburst@69/2 " ++
  "wide_awid@71/2 wide_awlen@73/8 wide_awprot@81/3 wide_awsize@84/3 wide_awuser@87/1 " ++
  "wide_awvalid@88/1 wide_bready@89/1 wide_rready@90/1 wide_wdata@91/16 wide_wlast@107/1 " ++
  "wide_wstrb@108/2 wide_wuser@110/1 wide_wvalid@111/1 ?@112/1 ?@113/1 ?@114/1"
#guard outputLayout ==
  "narrow_araddr@0/12 narrow_arburst@12/2 narrow_arid@14/2 narrow_arlen@16/8 narrow_arprot@24/3 " ++
  "narrow_arsize@27/3 narrow_aruser@30/1 narrow_arvalid@31/1 narrow_awaddr@32/12 " ++
  "narrow_awburst@44/2 narrow_awid@46/2 narrow_awlen@48/8 narrow_awprot@56/3 narrow_awsize@59/3 " ++
  "narrow_awuser@62/1 narrow_awvalid@63/1 narrow_bready@64/1 narrow_rready@65/1 " ++
  "narrow_wdata@66/8 narrow_wlast@74/1 narrow_wstrb@75/1 narrow_wuser@76/1 narrow_wvalid@77/1 " ++
  "wide_arready@78/1 wide_awready@79/1 wide_bid@80/2 wide_bresp@82/2 wide_buser@84/1 " ++
  "wide_bvalid@85/1 wide_rdata@86/16 wide_rid@102/2 wide_rlast@104/1 wide_rresp@105/2 " ++
  "wide_ruser@107/1 wide_rvalid@108/1 wide_wready@109/1"

/--
AXI width conversion with IdWidth = 2 and MaxOutstandingReqs = 2.
The reference tracks narrow transfers, byte assembly, routing by ID and backpressure.
Reset is bit 24. Wide ARVALID, AWVALID and WVALID are bits 56, 88 and 111.

Input bits 0–111 are live ports. Bits 112–114 are unconstrained synthesis choices.
Current state occupies bits 115–321.
The result packs outputs at bits 0–109 and next state at 110–316.
-/
def expected : Word :=
  let readynarrow_ar := bor (atBit (inputs 0 1)) (inv (T.var 146))
  let readynarrow_aw := bor (atBit (inputs 1 1)) (inv (T.var 178))
  let readynarrow_w := bor (atBit (inputs 23 1)) (inv (T.var 211))
  let readywide_b := bor (atBit (inputs 89 1)) (inv (T.var 179))
  let readywide_r := bor (atBit (inputs 90 1)) (inv (T.var 198))
  let reset := (atBit (inputs 24 1))
  let run := inv reset

  -- Derive transfer sizes and address metadata for both channels.
  let awShift := atBit (inputs 84 3)
  let awLength := (inputs 73 8)
  let awMeta := [awShift] ++ (inputs 69 2) ++ constant 3 0 ++ [atBit (inputs 57 12)]
  let arShift := atBit (inputs 52 3)
  let arLength := (inputs 41 8)
  let arMeta := [arShift] ++ (inputs 37 2) ++ constant 3 0 ++ [atBit (inputs 25 12)]

  -- Split a wide write into narrow transfers as the receiver accepts each beat.
  let sending := (T.var 214)
  let buffered := (T.var 217)
  let wFinal := inv (bxor (T.var 215) (T.var 216))
  let lastW := band (atBit (inputs 107 1)) wFinal
  let wValid := band sending (atBit (inputs 111 1))
  let wBeat := band wValid readynarrow_w
  let releaseW := bor (inv sending) (band (band (atBit (inputs 111 1)) readynarrow_w) lastW)
  let space := bor releaseW (inv buffered)
  let offer := band (atBit (inputs 88 1)) readynarrow_aw
  let wStart := band (bor offer buffered) releaseW
  let wMeta := select buffered (inputs 251 7) awMeta
  let store := band (band offer space) (bor (inv releaseW) buffered)
  let wAdvance := band wBeat (band (reduction (inputs 249 2)) (inv (reduction (inputs 246 3))))
  let wRestart := bor wStart (band wBeat wFinal)

  -- Associate each response with the corresponding read ID.
  let sId := (atBit (inputs 39 2))
  let incoming := (atBit (inputs 16 2))
  let head := (inputs 180 14)
  let idOut := atBit head 12
  let response := slice head 10 2
  let octet := slice head 1 8
  let rValid := (atBit (inputs 22 1))
  let v := (T.var 199)

  -- Decide which read slot can accept or retire a transaction.
  let command := (atBit (inputs 56 1))
  let terminal := (atBit (inputs 18 1))
  let offerTo0 := inv sId
  let arrive0 := inv incoming
  let readAt0 := inv idOut
  let r0Final := inv (bxor (T.var 194) (T.var 195))
  let offerTo1 := sId
  let arrive1 := incoming
  let readAt1 := idOut
  let r1Final := inv (bxor (T.var 196) (T.var 197))
  let used := (inputs 212 2)
  let available := inv (band command (bor (band offerTo0 (atBit used 0)) (band offerTo1
    (atBit used 1))))
  let arReady := band readynarrow_ar available
  let issue := band command arReady
  let lastByte := (bor (band readAt0 r0Final) (band readAt1 r1Final))
  let rRelease := bor (inv lastByte) readywide_r
  let rReady := bor rRelease (inv v)
  let take := band rReady rValid
  let retire := band v rRelease
  let newBeat := (inputs 18 1) ++ (inputs 8 8) ++ (inputs 21 1) ++ (inputs 19 2) ++ (inputs 16 2)
  let table := (inputs 296 14)
  let record := select incoming (slice table 7 7) (slice table 0 7)
  let wasFirst := (inputs 315 2)

  -- Update the first read slot, including partial data and response status.
  let r0New := band issue offerTo0
  let r0Done := band (band take terminal) arrive0
  let r0Active := band (bor (atBit used 0) r0New) (inv r0Done)
  let r0First := mux (band take arrive0) terminal (atBit wasFirst 0)
  let r0Start := band (band take (atBit wasFirst 0)) arrive0
  let r0Beat := band retire readAt0
  let r0Meta := record
  let r0Advance := band r0Beat (band (reduction (inputs 313 2)) (inv (reduction (inputs 310 3))))
  let r0Restart := bor r0Start (band r0Beat r0Final)
  let r0Bytes := select (T.var 258) (constant 8 0 ++ octet) (octet ++ constant 8 0)
  let r0Assembled := List.zipWith bor r0Bytes (inputs 260 16)
  let r0Prior := (inputs 276 2)
  let r0Status := select (lt r0Prior response) response r0Prior

  -- Update the second read slot.
  let r1New := band issue offerTo1
  let r1Done := band (band take terminal) arrive1
  let r1Active := band (bor (atBit used 1) r1New) (inv r1Done)
  let r1First := mux (band take arrive1) terminal (atBit wasFirst 1)
  let r1Start := band (band take (atBit wasFirst 1)) arrive1
  let r1Beat := band retire readAt1
  let r1Meta := record
  let r1Advance := band r1Beat (band (reduction (inputs 320 2)) (inv (reduction (inputs 317 3))))
  let r1Restart := bor r1Start (band r1Beat r1Final)
  let r1Bytes := select (T.var 259) (constant 8 0 ++ octet) (octet ++ constant 8 0)
  let r1Assembled := List.zipWith bor r1Bytes (inputs 278 16)
  let r1Prior := (inputs 294 2)
  let r1Status := select (lt r1Prior response) response r1Prior

  -- Advance each registered channel only when it can accept new data.
  let offernarrow_ar := atBit ([band command available])
  let acceptnarrow_ar := band readynarrow_ar offernarrow_ar
  let offernarrow_aw := atBit ([band (atBit (inputs 88 1)) space])
  let acceptnarrow_aw := band readynarrow_aw offernarrow_aw
  let offernarrow_w := atBit ([wValid])
  let acceptnarrow_w := band readynarrow_w offernarrow_w
  let offerwide_b := atBit ((inputs 7 1))
  let acceptwide_b := band readywide_b offerwide_b
  let offerwide_r := atBit ([band v lastByte])
  let acceptwide_r := band readywide_r offerwide_r

  -- Output ports, least significant bit first.
  (slice (inputs 115 30) 16 12) ++  -- [11:0] narrow_araddr
    (slice (inputs 115 30) 4 2) ++  -- [13:12] narrow_arburst
    (slice (inputs 115 30) 28 2) ++  -- [15:14] narrow_arid
    ((inputs 145 1) ++ slice (inputs 115 30) 9 7) ++  -- [23:16] narrow_arlen
    (slice (inputs 115 30) 1 3) ++  -- [26:24] narrow_arprot
    (slice (inputs 115 30) 6 3) ++  -- [29:27] narrow_arsize
    (slice (inputs 115 30) 0 1) ++  -- [30] narrow_aruser
    ([(T.var 146)]) ++  -- [31] narrow_arvalid
    (slice (inputs 147 30) 16 12) ++  -- [43:32] narrow_awaddr
    (slice (inputs 147 30) 4 2) ++  -- [45:44] narrow_awburst
    (slice (inputs 147 30) 28 2) ++  -- [47:46] narrow_awid
    ((inputs 177 1) ++ slice (inputs 147 30) 9 7) ++  -- [55:48] narrow_awlen
    (slice (inputs 147 30) 1 3) ++  -- [58:56] narrow_awprot
    (slice (inputs 147 30) 6 3) ++  -- [61:59] narrow_awsize
    (slice (inputs 147 30) 0 1) ++  -- [62] narrow_awuser
    ([(T.var 178)]) ++  -- [63] narrow_awvalid
    ([readywide_b]) ++  -- [64] narrow_bready
    ([rReady]) ++  -- [65] narrow_rready
    (slice (inputs 200 11) 3 8) ++  -- [73:66] narrow_wdata
    (slice (inputs 200 11) 0 1) ++  -- [74] narrow_wlast
    (slice (inputs 200 11) 2 1) ++  -- [75] narrow_wstrb
    (slice (inputs 200 11) 1 1) ++  -- [76] narrow_wuser
    ([(T.var 211)]) ++  -- [77] narrow_wvalid
    ([arReady]) ++  -- [78] wide_arready
    ([band readynarrow_aw space]) ++  -- [79] wide_awready
    (slice (inputs 218 5) 3 2) ++  -- [81:80] wide_bid
    (slice (inputs 218 5) 0 2) ++  -- [83:82] wide_bresp
    (slice (inputs 218 5) 2 1) ++  -- [84] wide_buser
    ([(T.var 179)]) ++  -- [85] wide_bvalid
    (slice (inputs 223 22) 4 16) ++  -- [101:86] wide_rdata
    (slice (inputs 223 22) 20 2) ++  -- [103:102] wide_rid
    (slice (inputs 223 22) 0 1) ++  -- [104] wide_rlast
    (slice (inputs 223 22) 2 2) ++  -- [106:105] wide_rresp
    (slice (inputs 223 22) 1 1) ++  -- [107] wide_ruser
    ([(T.var 198)]) ++  -- [108] wide_rvalid
    ([band (band sending readynarrow_w) wFinal]) ++  -- [109] wide_wready
  -- Next state, least significant bit first.
    (select acceptnarrow_ar (((inputs 55 1)) ++ ((inputs 49 3)) ++ ((inputs 37 2)) ++
      (constant 3 0) ++ (slice (select arShift ([T.const true] ++
      slice arLength 0 7) arLength) 1 7) ++ ((inputs 25 12)) ++
      ((inputs 39 2))) (inputs 115 30)) ++  -- [139:110]
    (select acceptnarrow_ar (slice (select arShift ([T.const true] ++
      slice arLength 0 7) arLength) 0 1) (inputs 145 1)) ++  -- [140]
    ([band run (bor offernarrow_ar (inv readynarrow_ar))]) ++  -- [141]
    (select acceptnarrow_aw (((inputs 87 1)) ++ ((inputs 81 3)) ++ ((inputs 69 2)) ++
      (constant 3 0) ++ (slice (select awShift ([T.const true] ++
      slice awLength 0 7) awLength) 1 7) ++ ((inputs 57 12)) ++
      ((inputs 71 2))) (inputs 147 30)) ++  -- [171:142]
    (select acceptnarrow_aw (slice (select awShift ([T.const true] ++
      slice awLength 0 7) awLength) 0 1) (inputs 177 1)) ++  -- [172]
    ([band run (bor offernarrow_aw (inv readynarrow_aw))]) ++  -- [173]
    ([band run (bor offerwide_b (inv readywide_b))]) ++  -- [174]
    (select take newBeat head) ++  -- [188:175]
    ([band run (mux r0Restart (.const false) (bxor (T.var 194) r0Beat))]) ++  -- [189]
    ([band run (mux r0Start (atBit r0Meta) (T.var 195))]) ++  -- [190]
    ([band run (mux r1Restart (.const false) (bxor (T.var 196) r1Beat))]) ++  -- [191]
    ([band run (mux r1Start (atBit r1Meta) (T.var 197))]) ++  -- [192]
    ([band run (bor offerwide_r (inv readywide_r))]) ++  -- [193]
    ([band run (bor rValid (inv rReady))]) ++  -- [194]
    (select acceptnarrow_w (([lastW]) ++ ((inputs 110 1)) ++
      (select (T.var 245) (slice (inputs 108 2) 1 1) (slice (inputs 108 2) 0 1)) ++
      (select (T.var 245) (slice (inputs 91 16) 8 8) (slice (inputs 91 16) 0 8)))
      (inputs 200 11)) ++  -- [205:195]
    ([band run (bor offernarrow_w (inv readynarrow_w))]) ++  -- [206]
    (gate run [r0Active, r1Active]) ++  -- [208:207]
    ([band run (bor (band sending (inv (band wBeat lastW))) wStart)]) ++  -- [209]
    ([band run (mux wRestart (.const false) (bxor (T.var 215) wBeat))]) ++  -- [210]
    ([band run (mux wStart (atBit wMeta) (T.var 216))]) ++  -- [211]
    ([band run (bor store (band buffered (inv releaseW)))]) ++  -- [212]
    (select acceptwide_b (((inputs 4 2)) ++ ((inputs 6 1)) ++ ((inputs 2 2))) (inputs 218 5)) ++  -- [217:213]
    (select acceptwide_r ((slice head 0 1) ++ (slice head 9 1) ++
      (List.zipWith bor (gate readAt0 r0Status) (gate readAt1 r1Status)) ++
      (List.zipWith bor (gate readAt0 r0Assembled) (gate readAt1 r1Assembled)) ++
      (slice head 12 2)) (inputs 223 22)) ++  -- [239:218]
    ([band run (mux wStart (atBit wMeta 6) (bxor (T.var 245) wAdvance))]) ++  -- [240]
    (gate run (select wStart (slice wMeta 3 3) (inputs 246 3))) ++  -- [243:241]
    (select reset (constant 2 3) (select wStart (slice wMeta 1 2) (inputs 249 2))) ++  -- [245:244]
    (select store awMeta (inputs 251 7)) ++  -- [252:246]
    ([band run (mux r0Start (atBit r0Meta 6) (bxor (T.var 258) r0Advance))]) ++  -- [253]
    ([band run (mux r1Start (atBit r1Meta 6) (bxor (T.var 259) r1Advance))]) ++  -- [254]
    (gate run (select (bor r0Start r0Beat) (gate (inv (bor r0Start r0Final)) r0Assembled)
      (inputs 260 16))) ++  -- [270:255]
    (gate run (select r0Beat (gate (inv r0Final) r0Status) r0Prior)) ++  -- [272:271]
    (gate run (select (bor r1Start r1Beat) (gate (inv (bor r1Start r1Final)) r1Assembled)
      (inputs 278 16))) ++  -- [288:273]
    (gate run (select r1Beat (gate (inv r1Final) r1Status) r1Prior)) ++  -- [290:289]
    (select (band issue (inv sId)) arMeta (slice table 0 7) ++
      select (band issue sId) arMeta (slice table 7 7)) ++  -- [304:291]
    (gate run (select r0Start (slice r0Meta 3 3) (inputs 310 3))) ++  -- [307:305]
    (select reset (constant 2 3) (select r0Start (slice r0Meta 1 2) (inputs 313 2))) ++  -- [309:308]
    (select reset (constant 2 3) [r0First, r1First]) ++  -- [311:310]
    (gate run (select r1Start (slice r1Meta 3 3) (inputs 317 3))) ++  -- [314:312]
    (select reset (constant 2 3) (select r1Start (slice r1Meta 1 2) (inputs 320 2)))  -- [316:315]

/-- The RTL and reference agree on every output and next-state bit for every assignment. -/
theorem step_agrees : ∀ e, values e rtl = values e expected := by
  exact Symbolic.sound 24 rtl expected (by decide +kernel)

/-- Agreement extends to every finite input history from a common initial state. -/
theorem history_agrees :
    ∀ s us, history rtl inputBits nextOffset s us = history expected inputBits nextOffset s us := by
  exact Symbolic.history_eq _ _ _ _ step_agrees

#print axioms step_agrees
#print axioms history_agrees
