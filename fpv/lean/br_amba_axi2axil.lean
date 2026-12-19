-- SPDX-License-Identifier: Apache-2.0

import Rtl

open Symbolic

set_option linter.unusedVariables false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

#guard inputBits == 189 && nextOffset == 161

-- Each entry is name@offset/width. A dash marks an unused port and ? a free input.
#guard inputLayout ==
  "axi_araddr@0/12 axi_arburst@12/2 axi_arid@14/4 axi_arlen@18/8 axi_arprot@26/3 " ++
  "axi_arsize@29/3 axi_aruser@32/8 axi_arvalid@40/1 axi_awaddr@41/12 axi_awburst@53/2 " ++
  "axi_awid@55/4 axi_awlen@59/8 axi_awprot@67/3 axi_awsize@70/3 axi_awuser@73/8 " ++
  "axi_awvalid@81/1 axi_bready@82/1 axi_rready@83/1 axi_wdata@84/32 axi_wlast@-/1 " ++
  "axi_wstrb@116/4 axi_wuser@120/8 axi_wvalid@128/1 axil_arready@129/1 axil_awready@130/1 " ++
  "axil_bresp@131/2 axil_buser@133/8 axil_bvalid@141/1 axil_rdata@142/32 axil_rresp@174/2 " ++
  "axil_ruser@176/8 axil_rvalid@184/1 axil_wready@185/1 clk@-/1 rst@186/1 ?@187/2"
#guard outputLayout ==
  "axi_arready@0/1 axi_awready@1/1 axi_bid@2/4 axi_bresp@6/2 axi_buser@8/8 axi_bvalid@16/1 " ++
  "axi_rdata@17/32 axi_rid@49/4 axi_rlast@53/1 axi_rresp@54/2 axi_ruser@56/8 axi_rvalid@64/1 " ++
  "axi_wready@65/1 axil_araddr@66/12 axil_arprot@78/3 axil_aruser@81/8 axil_arvalid@89/1 " ++
  "axil_awaddr@90/12 axil_awprot@102/3 axil_awuser@105/8 axil_awvalid@113/1 axil_bready@114/1 " ++
  "axil_rready@115/1 axil_wdata@116/32 axil_wstrb@148/4 axil_wuser@152/8 axil_wvalid@160/1"

/--
AXI to AXI-Lite conversion at the module defaults.
The reference issues individual transfers, updates burst addresses and tracks responses.
AXI ARVALID, AWVALID and WVALID are bits 40, 81 and 128. Reset is bit 186.

Input bits 0–186 are live ports. Bits 187–188 are unconstrained synthesis choices.
Current state occupies bits 189–574.
The result packs outputs at bits 0–160 and next state at 161–546.
-/
def expected : Word :=
  let reset := (atBit (inputs 186 1))
  let run := inv reset

  -- Capture and unpack the read command.
  let rdPacket := (inputs 32 8) ++ (inputs 26 3) ++ (inputs 12 2) ++ (inputs 29 3) ++
    (inputs 18 8) ++ (inputs 14 4) ++ (inputs 0 12)
  let rduser := slice (inputs 363 40) 0 8
  let rdprot := slice (inputs 363 40) 8 3
  let rdburst := slice (inputs 363 40) 11 2
  let rdsize := slice (inputs 363 40) 13 3
  let rdlen := slice (inputs 363 40) 16 8
  let rdid := slice (inputs 363 40) 24 4
  let rdaddr := slice (inputs 363 40) 28 12
  let rdOpen := (T.var 189)
  let rdNew := (atBit (inputs 40 1))
  let rdOffer := bor (inv rdOpen) rdNew
  let rdRequest := select rdOpen rdPacket (inputs 479 40)
  let rdPresent := (T.var 411)
  let rdIndex := (inputs 403 8)
  let rdLast := sameWord rdIndex rdlen
  let rdLite := band rdPresent (inv (T.var 412))
  let rdIssue := band rdLite (atBit (inputs 129 1))
  let rdFinish := band rdIssue rdLast
  let rdRoom := bor rdFinish (inv rdPresent)

  -- Update the read address, including wrapping bursts.
  let rdOffset := (List.range 3).foldl (fun a j => select (atBit rdsize j) ((constant (2^j) 0 ++
    a).take 12) a) (rdIndex ++ constant 4 0)
  let rdMask := (List.range 3).foldl (fun a j => select (atBit rdsize j) ((constant (2^j) 0 ++
    a).take 12) a) (constant 12 4095)
  let rdAdvanced := plus rdaddr rdOffset
  let rdIncremented := select (inv (reduction rdIndex)) rdaddr
    (List.zipWith band rdAdvanced rdMask)
  let rdSpan := (List.range 3).foldl (fun a j => select (atBit rdsize j) ((constant (2^j) 0 ++
    a).take 12) a) (plus (rdlen ++ constant 4 0) (constant 12 1))
  let rdLow := minus rdSpan (constant 12 1)
  let rdWrapped := List.zipWith bor (List.zipWith band rdaddr (rdLow.map inv))
    (List.zipWith band rdAdvanced rdLow)
  let rdAddress := select (sameWord rdburst (constant 2 2)) rdWrapped (select (sameWord rdburst
    (constant 2 1)) rdIncremented rdaddr)
  let rdPush := [rdLast] ++ rdid

  -- Route read responses and update outstanding reads.
  let rdHead := (List.range 16).foldl (fun acc j =>
    select (sameWord (inputs 358 4) (constant 4 j)) (slice (inputs 278 80) (j*5) 5) acc)
    (constant 5 0)
  let rdFinal := atBit rdHead
  let rdHave := inv (T.var 362)
  let rdReady := (atBit (inputs 83 1))
  let rdReply := (atBit (inputs 184 1))
  let rdRelease := rdReady
  let rdAccept := band rdRelease rdHave
  let rdTake := band rdReply rdAccept
  let rdMatch := band rdHave rdReply
  let rdStatus := (inputs 174 2)
  let rdMove := bor rdIssue rdTake
  let rdAdded := [rdIssue] ++ constant 3 0
  let rdRemoved := [rdTake] ++ constant 3 0
  let rdLevel := minus (plus (inputs 463 4) rdAdded) rdRemoved
  let rdSpace := minus (plus (inputs 471 4) rdRemoved) rdAdded
  let rdRdInc := plus (inputs 467 4) (constant 4 1)
  let rdRdWrapped := select (lt (constant 4 13) rdRdInc) (minus rdRdInc (constant 4 14)) rdRdInc
  let rdRdNext := gate run (select rdTake rdRdWrapped (inputs 467 4))
  let rdWrInc := plus (inputs 475 4) (constant 4 1)
  let rdWrWrapped := select (sameWord (inputs 475 4) (constant 4 13)) (constant 4 0) rdWrInc
  let rdWrNext := gate run (select rdIssue rdWrWrapped (inputs 475 4))

  -- Capture and unpack the write command.
  let wrPacket := (inputs 73 8) ++ (inputs 67 3) ++ (inputs 53 2) ++ (inputs 70 3) ++
    (inputs 59 8) ++ (inputs 55 4) ++ (inputs 41 12)
  let wruser := slice (inputs 413 40) 0 8
  let wrprot := slice (inputs 413 40) 8 3
  let wrburst := slice (inputs 413 40) 11 2
  let wrsize := slice (inputs 413 40) 13 3
  let wrlen := slice (inputs 413 40) 16 8
  let wrid := slice (inputs 413 40) 24 4
  let wraddr := slice (inputs 413 40) 28 12
  let wrOpen := (T.var 190)
  let wrNew := (atBit (inputs 81 1))
  let wrOffer := bor (inv wrOpen) wrNew
  let wrRequest := select wrOpen wrPacket (inputs 535 40)
  let wrPresent := (T.var 461)
  let wrIndex := (inputs 453 8)
  let wrLast := sameWord wrIndex wrlen
  let wrLite := band wrPresent (inv (T.var 462))
  let wrIssue := band wrLite (atBit (inputs 130 1))
  let wrFinish := band wrIssue wrLast
  let wrRoom := bor wrFinish (inv wrPresent)

  -- Update the write address, including wrapping bursts.
  let wrOffset := (List.range 3).foldl (fun a j => select (atBit wrsize j) ((constant (2^j) 0 ++
    a).take 12) a) (wrIndex ++ constant 4 0)
  let wrMask := (List.range 3).foldl (fun a j => select (atBit wrsize j) ((constant (2^j) 0 ++
    a).take 12) a) (constant 12 4095)
  let wrAdvanced := plus wraddr wrOffset
  let wrIncremented := select (inv (reduction wrIndex)) wraddr
    (List.zipWith band wrAdvanced wrMask)
  let wrSpan := (List.range 3).foldl (fun a j => select (atBit wrsize j) ((constant (2^j) 0 ++
    a).take 12) a) (plus (wrlen ++ constant 4 0) (constant 12 1))
  let wrLow := minus wrSpan (constant 12 1)
  let wrWrapped := List.zipWith bor (List.zipWith band wraddr (wrLow.map inv))
    (List.zipWith band wrAdvanced wrLow)
  let wrAddress := select (sameWord wrburst (constant 2 2)) wrWrapped (select (sameWord wrburst
    (constant 2 1)) wrIncremented wraddr)
  let wrPush := [wrLast] ++ wrid

  -- Combine write responses and update outstanding writes.
  let wrHead := (List.range 16).foldl (fun acc j =>
    select (sameWord (inputs 271 4) (constant 4 j)) (slice (inputs 191 80) (j*5) 5) acc)
    (constant 5 0)
  let wrFinal := atBit wrHead
  let wrHave := inv (T.var 277)
  let wrReady := (atBit (inputs 82 1))
  let wrReply := (atBit (inputs 141 1))
  let wrRelease := bor (inv wrFinal) wrReady
  let wrAccept := band wrRelease wrHave
  let wrTake := band wrReply wrAccept
  let wrMatch := band wrHave wrReply
  let wrStatus := (inputs 131 2)
  let wrPrior := (inputs 275 2)
  let wrAggregate := select (reduction wrPrior) wrPrior wrStatus
  let wrMove := bor wrIssue wrTake
  let wrAdded := [wrIssue] ++ constant 3 0
  let wrRemoved := [wrTake] ++ constant 3 0
  let wrLevel := minus (plus (inputs 519 4) wrAdded) wrRemoved
  let wrSpace := minus (plus (inputs 527 4) wrRemoved) wrAdded
  let wrRdInc := plus (inputs 523 4) (constant 4 1)
  let wrRdWrapped := select (lt (constant 4 13) wrRdInc) (minus wrRdInc (constant 4 14)) wrRdInc
  let wrRdNext := gate run (select wrTake wrRdWrapped (inputs 523 4))
  let wrWrInc := plus (inputs 531 4) (constant 4 1)
  let wrWrWrapped := select (sameWord (inputs 531 4) (constant 4 13)) (constant 4 0) wrWrInc
  let wrWrNext := gate run (select wrIssue wrWrWrapped (inputs 531 4))

  -- Output ports, least significant bit first.
  ([rdOpen]) ++  -- [0] axi_arready
    ([wrOpen]) ++  -- [1] axi_awready
    (slice wrHead 1 4) ++  -- [5:2] axi_bid
    (wrAggregate) ++  -- [7:6] axi_bresp
    ((inputs 133 8)) ++  -- [15:8] axi_buser
    ([band wrFinal wrMatch]) ++  -- [16] axi_bvalid
    ((inputs 142 32)) ++  -- [48:17] axi_rdata
    (slice rdHead 1 4) ++  -- [52:49] axi_rid
    ([rdFinal]) ++  -- [53] axi_rlast
    (rdStatus) ++  -- [55:54] axi_rresp
    ((inputs 176 8)) ++  -- [63:56] axi_ruser
    ([rdMatch]) ++  -- [64] axi_rvalid
    ([(atBit (inputs 185 1))]) ++  -- [65] axi_wready
    (rdAddress) ++  -- [77:66] axil_araddr
    (rdprot) ++  -- [80:78] axil_arprot
    (rduser) ++  -- [88:81] axil_aruser
    ([rdLite]) ++  -- [89] axil_arvalid
    (wrAddress) ++  -- [101:90] axil_awaddr
    (wrprot) ++  -- [104:102] axil_awprot
    (wruser) ++  -- [112:105] axil_awuser
    ([wrLite]) ++  -- [113] axil_awvalid
    ([wrAccept]) ++  -- [114] axil_bready
    ([rdAccept]) ++  -- [115] axil_rready
    ((inputs 84 32)) ++  -- [147:116] axil_wdata
    ((inputs 116 4)) ++  -- [151:148] axil_wstrb
    ((inputs 120 8)) ++  -- [159:152] axil_wuser
    ((inputs 128 1)) ++  -- [160] axil_wvalid
  -- Next state, least significant bit first.
    ([bor reset (bor rdRoom (band rdOpen (inv rdNew)))]) ++  -- [161]
    ([bor reset (bor wrRoom (band wrOpen (inv wrNew)))]) ++  -- [162]
    ((List.range 16).flatMap (fun j => select (band wrIssue (sameWord (inputs 531 4)
      (constant 4 j))) wrPush (slice (inputs 191 80) (j*5) 5))) ++  -- [242:163]
    (wrRdNext) ++  -- [246:243]
    (gate run (select wrTake (gate (inv wrFinal) wrAggregate) wrPrior)) ++  -- [248:247]
    ([mux reset (T.const true) (mux wrMove (inv (reduction wrLevel)) (T.var 277))]) ++  -- [249]
    ((List.range 16).flatMap (fun j => select (band rdIssue (sameWord (inputs 475 4)
      (constant 4 j))) rdPush (slice (inputs 278 80) (j*5) 5))) ++  -- [329:250]
    (rdRdNext) ++  -- [333:330]
    ([mux reset (T.const true) (mux rdMove (inv (reduction rdLevel)) (T.var 362))]) ++  -- [334]
    (select (band rdRoom rdOffer) rdRequest (inputs 363 40)) ++  -- [374:335]
    (gate (band run (inv rdFinish)) (plus rdIndex ([rdIssue] ++ constant 7 0))) ++  -- [382:375]
    ([band run (bor rdOffer (inv rdRoom))]) ++  -- [383]
    ([mux reset (T.const false) (mux rdMove (inv (reduction rdSpace)) (T.var 412))]) ++  -- [384]
    (select (band wrRoom wrOffer) wrRequest (inputs 413 40)) ++  -- [424:385]
    (gate (band run (inv wrFinish)) (plus wrIndex ([wrIssue] ++ constant 7 0))) ++  -- [432:425]
    ([band run (bor wrOffer (inv wrRoom))]) ++  -- [433]
    ([mux reset (T.const false) (mux wrMove (inv (reduction wrSpace)) (T.var 462))]) ++  -- [434]
    (select reset (constant 4 0) rdLevel) ++  -- [438:435]
    (rdRdNext) ++  -- [442:439]
    (select reset (constant 4 14) rdSpace) ++  -- [446:443]
    (rdWrNext) ++  -- [450:447]
    (select (band (band (inv rdRoom) rdOpen) rdNew) rdPacket (inputs 479 40)) ++  -- [490:451]
    (select reset (constant 4 0) wrLevel) ++  -- [494:491]
    (wrRdNext) ++  -- [498:495]
    (select reset (constant 4 14) wrSpace) ++  -- [502:499]
    (wrWrNext) ++  -- [506:503]
    (select (band (band (inv wrRoom) wrOpen) wrNew) wrPacket (inputs 535 40))  -- [546:507]

set_option Elab.async true

checkSlices bridge_agrees (rtl, expected) 547

/-- The RTL and reference agree on every output and next-state bit for every assignment. -/
theorem step_agrees : ∀ e, values e rtl = values e expected :=
  bridge_agrees

/-- Agreement extends to every finite input history from a common initial state. -/
theorem history_agrees :
    ∀ s us, history rtl inputBits nextOffset s us = history expected inputBits nextOffset s us := by
  exact Symbolic.history_eq _ _ _ _ step_agrees

#print axioms step_agrees
#print axioms history_agrees
