-- SPDX-License-Identifier: Apache-2.0

import Rtl

open Symbolic

set_option linter.unusedVariables false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

#guard inputBits == 150 && nextOffset == 144

-- Each entry is name@offset/width. A dash marks an unused port and ? a free input.
#guard inputLayout ==
  "clk@-/1 downstream_arready@0/1 downstream_awready@1/1 downstream_bid@-/1 " ++
  "downstream_bresp@2/2 downstream_buser@4/1 downstream_bvalid@5/1 downstream_rdata@6/32 " ++
  "downstream_rid@-/1 downstream_rlast@-/1 downstream_rresp@38/2 downstream_ruser@40/1 " ++
  "downstream_rvalid@41/1 downstream_wready@42/1 isolate_req@43/1 rst@44/1 " ++
  "upstream_araddr@45/12 upstream_arburst@57/2 upstream_arcache@59/4 upstream_arid@63/1 " ++
  "upstream_arlen@64/1 upstream_arprot@65/3 upstream_arsize@68/3 upstream_aruser@71/1 " ++
  "upstream_arvalid@72/1 upstream_awaddr@73/12 upstream_awburst@85/2 upstream_awcache@87/4 " ++
  "upstream_awid@91/1 upstream_awlen@92/1 upstream_awprot@93/3 upstream_awsize@96/3 " ++
  "upstream_awuser@99/1 upstream_awvalid@100/1 upstream_bready@101/1 upstream_rready@102/1 " ++
  "upstream_wdata@103/32 upstream_wlast@135/1 upstream_wstrb@136/4 upstream_wuser@140/1 " ++
  "upstream_wvalid@141/1 ?@142/2 ?@144/2 ?@146/2 ?@148/2"
#guard outputLayout ==
  "downstream_araddr@0/12 downstream_arburst@12/2 downstream_arcache@14/4 downstream_arid@18/1 " ++
  "downstream_arlen@19/1 downstream_arprot@20/3 downstream_arsize@23/3 downstream_aruser@26/1 " ++
  "downstream_arvalid@27/1 downstream_awaddr@28/12 downstream_awburst@40/2 " ++
  "downstream_awcache@42/4 downstream_awid@46/1 downstream_awlen@47/1 downstream_awprot@48/3 " ++
  "downstream_awsize@51/3 downstream_awuser@54/1 downstream_awvalid@55/1 downstream_bready@56/1 " ++
  "downstream_rready@57/1 downstream_wdata@58/32 downstream_wlast@90/1 downstream_wstrb@91/4 " ++
  "downstream_wuser@95/1 downstream_wvalid@96/1 isolate_done@97/1 upstream_arready@98/1 " ++
  "upstream_awready@99/1 upstream_bid@100/1 upstream_bresp@101/2 upstream_buser@103/1 " ++
  "upstream_bvalid@104/1 upstream_rdata@105/32 upstream_rid@137/1 upstream_rlast@138/1 " ++
  "upstream_rresp@139/2 upstream_ruser@141/1 upstream_rvalid@142/1 upstream_wready@143/1"

/--
AXI subordinate isolation with one ID and four outstanding requests per direction.
MaxAxiBurstLen = 1 and UseDynamicFifoForReadTracker = 0.
The reference tracks isolation handshakes, outstanding counts and response queues.
Isolation request and reset are bits 43 and 44. Upstream ARVALID and AWVALID are bits 72 and 100.

Input bits 0–141 are live ports. Bits 142–149 are unconstrained synthesis choices.
Current state occupies bits 150–249.
The result packs outputs at bits 0–143 and next state at 144–243.
-/
def expected : Word :=
  let reset := (atBit (inputs 44 1))
  let run := inv reset
  let ask := (atBit (inputs 43 1))

  -- Track separate read and write isolation modes.
  let rdHold := sameWord (inputs 150 2) (constant 2 2)
  let rdIso := bor (sameWord (inputs 150 2) (constant 2 1)) rdHold
  let rdAccept := bor (atBit (inputs 0 1)) rdIso
  let wrHold := sameWord (inputs 158 2) (constant 2 2)
  let wrIso := bor (sameWord (inputs 158 2) (constant 2 1)) wrHold
  let wrAccept := bor (atBit (inputs 1 1)) wrIso
  let hold := wrHold
  let pad := T.const false
  let space := T.const true
  let aReady := band (band wrAccept (inv (T.var 162))) (lt (inputs 163 3) (constant 3 4))
  let wAccept := bor (atBit (inputs 42 1)) wrIso
  let wReady := band (inv (T.var 170)) wAccept

  -- Pair write addresses and data when they arrive in different cycles.
  let aDebt := (inputs 156 2)
  let wDebt := (inputs 160 2)
  let hasA := reduction aDebt
  let hasW := reduction wDebt
  let aligned := band hold (inv (bor hasA hasW))
  let aFirst := lt wDebt aDebt
  let wFirst := lt aDebt wDebt
  let roomA := band space (inv (bor hasA (bor aligned (band hold aFirst))))
  let aOffer := band (atBit (inputs 100 1)) roomA
  let aPaid := band aOffer aReady
  let paired := T.const true
  let roomW := band paired (inv (bor hasW (bor aligned (band hold wFirst))))
  let wOffer := band (bor pad (atBit (inputs 141 1))) roomW
  let wPaid := band wOffer wReady
  let onlyA := band aPaid (inv wPaid)
  let onlyW := band wPaid (inv aPaid)
  let aDebtUp := band onlyA (inv hasW)
  let aDebtDown := band onlyW hasA
  let wDebtUp := band onlyW (inv hasA)
  let wDebtDown := band onlyA hasW

  -- Account for outstanding work as the two channels accept requests.
  let rdAllowed := lt (inputs 153 3) (constant 3 4)
  let wrAllowed := lt (inputs 163 3) (constant 3 4)
  let rdOffer := band (atBit (inputs 72 1)) (inv rdHold)
  let rdPush := band (band rdOffer rdAccept) rdAllowed
  let addrPush := band (band aOffer wrAccept) wrAllowed
  let lastPush := band (band wOffer wAccept) (atBit (inputs 135 1))
  let haveA := bor (inv (T.var 213)) addrPush
  let haveW := bor (inv (T.var 224)) lastPush
  let wrPush := band haveW haveA
  let matched := band (inv (T.var 223)) wrPush
  let countA := band (inv (T.var 162)) addrPush
  let countW := band (inv (T.var 170)) lastPush
  let addrChange := bor countA matched
  let addrCount := minus (plus (inputs 242 2) ([countA] ++ constant 1 0)) ([matched] ++
    constant 1 0)
  let addrRoom := minus (plus (inputs 244 2) ([matched] ++ constant 1 0)) ([countA] ++
    constant 1 0)
  let dataChange := bor countW matched
  let dataCount := minus (plus (inputs 246 2) ([countW] ++ constant 1 0)) ([matched] ++
    constant 1 0)
  let dataRoom := minus (plus (inputs 248 2) ([matched] ++ constant 1 0)) ([countW] ++
    constant 1 0)

  -- Read replies and the transition out of isolation.
  let rdPending := (T.var 168)
  let rdFinal := inv (T.var 214)
  let rdReady := bor (atBit (inputs 102 1)) (inv (T.var 169))
  let rdProvided := mux rdIso rdPending (atBit (inputs 41 1))
  let rdOfferReply := band rdProvided rdPending
  let rdPlace := band rdReady rdOfferReply
  let rdRetire := band rdPlace rdFinal
  let rdPop := band rdRetire rdPending
  let rdAdd := band (inv (T.var 152)) rdPush
  let rdPayload := select rdIso (constant 35 4) ((inputs 40 1) ++ (inputs 38 2) ++ (inputs 6 32))
  let rdIncrement := rdPush
  let rdLevel := minus (plus (inputs 153 3) ([rdIncrement] ++ constant 2 0)) ([rdPop] ++
    constant 2 0)
  let rdChange := bor rdAdd rdPop
  let rdCount := minus (plus (inputs 215 3) ([rdAdd] ++ constant 2 0)) ([rdPop] ++ constant 2 0)
  let rdRoom := minus (plus (inputs 219 3) ([rdPop] ++ constant 2 0)) ([rdAdd] ++ constant 2 0)
  let rdWaiting := (T.var 218)
  let rdStored := (inputs 215 3)
  let rdSpace := bor (inv rdWaiting) rdRetire
  let rdNextHead := bor (inv (reduction rdStored)) (band (sameWord rdStored
    (constant 3 1)) rdRetire)
  let rdPass := band rdSpace rdNextHead
  let rdRead := band (band rdSpace (lt ([rdWaiting] ++ constant 2 0) rdStored)) (inv rdPass)
  let rdLoad := bor rdRead (band rdPush rdPass)
  let rdVacate := bor rdRetire (inv rdPending)
  let rdComplete := (T.var 211)
  let rdNext := select rdHold (select rdComplete (constant 2 0) (constant 2 2)) (select rdIso
    (select ask (constant 2 1) (constant 2 2)) (gate (inv (reduction
    (inputs 150 2))) [ask,.const false]))

  -- Write replies and the transition out of isolation.
  let wrPending := (T.var 166)
  let wrFinal := inv (T.var 222)
  let wrReady := bor (atBit (inputs 101 1)) (inv (T.var 167))
  let wrProvided := mux wrIso wrPending (atBit (inputs 5 1))
  let wrOfferReply := band wrProvided wrPending
  let wrPlace := band wrReady wrOfferReply
  let wrRetire := band wrPlace wrFinal
  let wrPop := band wrRetire wrPending
  let wrAdd := band (inv (T.var 223)) wrPush
  let wrPayload := select wrIso (constant 3 4) ((inputs 4 1) ++ (inputs 2 2))
  let wrIncrement := countA
  let wrLevel := minus (plus (inputs 163 3) ([wrIncrement] ++ constant 2 0)) ([wrPop] ++
    constant 2 0)
  let wrChange := bor wrAdd wrPop
  let wrCount := minus (plus (inputs 225 3) ([wrAdd] ++ constant 2 0)) ([wrPop] ++ constant 2 0)
  let wrRoom := minus (plus (inputs 237 3) ([wrPop] ++ constant 2 0)) ([wrAdd] ++ constant 2 0)
  let wrWaiting := (T.var 228)
  let wrStored := (inputs 225 3)
  let wrSpace := bor (inv wrWaiting) wrRetire
  let wrNextHead := bor (inv (reduction wrStored)) (band (sameWord wrStored
    (constant 3 1)) wrRetire)
  let wrPass := band wrSpace wrNextHead
  let wrRead := band (band wrSpace (lt ([wrWaiting] ++ constant 2 0) wrStored)) (inv wrPass)
  let wrLoad := bor wrRead (band wrPush wrPass)
  let wrVacate := bor wrRetire (inv wrPending)
  let wrComplete := band aligned (band (T.var 212) (T.var 213))
  let wrNext := select wrHold (select wrComplete (constant 2 0) (constant 2 2)) (select wrIso
    (select ask (constant 2 1) (constant 2 2)) (gate (inv (reduction
    (inputs 158 2))) [ask,.const false]))

  -- Advance the buffered write responses.
  let wrFromRam := (List.range 4).foldl (fun a i =>
    mux (sameWord (inputs 235 2) (constant 2 i)) (atBit (inputs 231 4) i) a) (.const false)
  let wrWrite := band wrAdd (inv wrPass)
  let wrRdInc := plus (inputs 229 2) (constant 2 1)
  let wrRdNext := gate run (select wrRead (select (lt (constant 2 2) wrRdInc) (minus wrRdInc
    (constant 2 3)) wrRdInc) (inputs 229 2))
  let wrWrInc := plus (inputs 240 2) [wrWrite, .const false]
  let wrWrap := band wrWrite (sameWord (inputs 240 2) (constant 2 2))

  -- Output ports, least significant bit first.
  ((inputs 45 12)) ++  -- [11:0] downstream_araddr
    ((inputs 57 2)) ++  -- [13:12] downstream_arburst
    ((inputs 59 4)) ++  -- [17:14] downstream_arcache
    ((inputs 63 1)) ++  -- [18] downstream_arid
    ((inputs 64 1)) ++  -- [19] downstream_arlen
    ((inputs 65 3)) ++  -- [22:20] downstream_arprot
    ((inputs 68 3)) ++  -- [25:23] downstream_arsize
    ((inputs 71 1)) ++  -- [26] downstream_aruser
    ([band (band (band rdOffer (inv (T.var 152))) rdAllowed) (inv rdIso)]) ++  -- [27] downstream_arvalid
    ((inputs 73 12)) ++  -- [39:28] downstream_awaddr
    ((inputs 85 2)) ++  -- [41:40] downstream_awburst
    ((inputs 87 4)) ++  -- [45:42] downstream_awcache
    ((inputs 91 1)) ++  -- [46] downstream_awid
    ((inputs 92 1)) ++  -- [47] downstream_awlen
    ((inputs 93 3)) ++  -- [50:48] downstream_awprot
    ((inputs 96 3)) ++  -- [53:51] downstream_awsize
    ((inputs 99 1)) ++  -- [54] downstream_awuser
    ([band (band (band aOffer (inv (T.var 162))) wrAllowed) (inv wrIso)]) ++  -- [55] downstream_awvalid
    ([mux wrIso (.const true) (band wrPending wrReady)]) ++  -- [56] downstream_bready
    ([mux rdIso (.const true) (band rdPending rdReady)]) ++  -- [57] downstream_rready
    ((inputs 103 32)) ++  -- [89:58] downstream_wdata
    ((inputs 135 1)) ++  -- [90] downstream_wlast
    ((inputs 136 4)) ++  -- [94:91] downstream_wstrb
    ((inputs 140 1)) ++  -- [95] downstream_wuser
    ([band (band wOffer (inv (T.var 170))) (inv wrIso)]) ++  -- [96] downstream_wvalid
    ([(T.var 171)]) ++  -- [97] isolate_done
    ([band (band rdAccept rdAllowed) (inv rdHold)]) ++  -- [98] upstream_arready
    ([band (band aReady roomA) (inv pad)]) ++  -- [99] upstream_awready
    ([T.const false]) ++  -- [100] upstream_bid
    (slice (inputs 172 3) 1 2) ++  -- [102:101] upstream_bresp
    (slice (inputs 172 3) 0 1) ++  -- [103] upstream_buser
    ([(T.var 167)]) ++  -- [104] upstream_bvalid
    (slice (inputs 175 35) 3 32) ++  -- [136:105] upstream_rdata
    ([T.const false]) ++  -- [137] upstream_rid
    ([(T.var 210)]) ++  -- [138] upstream_rlast
    (slice (inputs 175 35) 1 2) ++  -- [140:139] upstream_rresp
    (slice (inputs 175 35) 0 1) ++  -- [141] upstream_ruser
    ([(T.var 169)]) ++  -- [142] upstream_rvalid
    ([band (band wReady roomW) (inv pad)]) ++  -- [143] upstream_wready
  -- Next state, least significant bit first.
    (gate run rdNext) ++  -- [145:144]
    ([mux reset (.const false) (mux rdChange (inv (reduction rdRoom)) (T.var 152))]) ++  -- [146]
    (gate run (select (bor rdIncrement rdPop) rdLevel (inputs 153 3))) ++  -- [149:147]
    (gate run (select aDebtUp (plus aDebt (constant 2 1)) (select aDebtDown (minus aDebt
      (constant 2 1)) aDebt))) ++  -- [151:150]
    (gate run wrNext) ++  -- [153:152]
    (gate run (select wDebtUp (plus wDebt (constant 2 1)) (select wDebtDown (minus wDebt
      (constant 2 1)) wDebt))) ++  -- [155:154]
    ([mux reset (.const false) (mux addrChange (inv (reduction addrRoom)) (T.var 162))]) ++  -- [156]
    (gate run (select (bor wrIncrement wrPop) wrLevel (inputs 163 3))) ++  -- [159:157]
    ([band run (bor wrLoad (inv wrVacate))]) ++  -- [160]
    ([band run (bor wrOfferReply (inv wrReady))]) ++  -- [161]
    ([band run (bor rdLoad (inv rdVacate))]) ++  -- [162]
    ([band run (bor rdOfferReply (inv rdReady))]) ++  -- [163]
    ([mux reset (.const false) (mux dataChange (inv (reduction dataRoom)) (T.var 170))]) ++  -- [164]
    ([band run (mux (T.var 171) (bor rdIso wrIso) (band rdIso wrIso))]) ++  -- [165]
    (select wrPlace wrPayload (inputs 172 3)) ++  -- [168:166]
    (select rdPlace rdPayload (inputs 175 35)) ++  -- [203:169]
    ([mux rdPlace rdFinal (T.var 210)]) ++  -- [204]
    ([mux reset (.const true) (mux rdChange (inv (reduction rdCount)) (T.var 211))]) ++  -- [205]
    ([mux reset (.const true) (mux wrChange (inv (reduction wrCount)) (T.var 212))]) ++  -- [206]
    ([mux reset (.const true) (mux addrChange (inv (reduction addrCount)) (T.var 213))]) ++  -- [207]
    ([mux (band rdVacate rdLoad) (.const false) (T.var 214)]) ++  -- [208]
    (select reset (constant 3 0) (select rdChange rdCount (inputs 215 3))) ++  -- [211:209]
    ([band run (mux (bor rdLoad rdPop) (bxor (bxor rdWaiting rdLoad) rdPop) rdWaiting)]) ++  -- [212]
    (select reset (constant 3 4) (select rdChange rdRoom (inputs 219 3))) ++  -- [215:213]
    ([mux (band wrVacate wrLoad) (band wrRead wrFromRam) (T.var 222)]) ++  -- [216]
    ([mux reset (.const false) (mux wrChange (inv (reduction wrRoom)) (T.var 223))]) ++  -- [217]
    ([mux reset (.const true) (mux dataChange (inv (reduction dataCount)) (T.var 224))]) ++  -- [218]
    (select reset (constant 3 0) (select wrChange wrCount (inputs 225 3))) ++  -- [221:219]
    ([band run (mux (bor wrLoad wrPop) (bxor (bxor wrWaiting wrLoad) wrPop) wrWaiting)]) ++  -- [222]
    (wrRdNext) ++  -- [224:223]
    ((List.range 4).map (fun i => band (inv (band wrWrite (sameWord (inputs 240 2)
      (constant 2 i)))) (atBit (inputs 231 4) i))) ++  -- [228:225]
    (wrRdNext) ++  -- [230:229]
    (select reset (constant 3 4) (select wrChange wrRoom (inputs 237 3))) ++  -- [233:231]
    (select reset (constant 2 0) (select (bor wrWrite wrWrap) (gate (inv wrWrap) wrWrInc)
      (inputs 240 2))) ++  -- [235:234]
    (select reset (constant 2 0) (select addrChange addrCount (inputs 242 2))) ++  -- [237:236]
    (select reset (constant 2 2) (select addrChange addrRoom (inputs 244 2))) ++  -- [239:238]
    (select reset (constant 2 0) (select dataChange dataCount (inputs 246 2))) ++  -- [241:240]
    (select reset (constant 2 2) (select dataChange dataRoom (inputs 248 2)))  -- [243:242]

/-- The RTL and reference agree on every output and next-state bit for every assignment. -/
theorem step_agrees : ∀ e, values e rtl = values e expected := by
  exact Symbolic.sound 24 rtl expected (by decide +kernel)

/-- Agreement extends to every finite input history from a common initial state. -/
theorem history_agrees :
    ∀ s us, history rtl inputBits nextOffset s us = history expected inputBits nextOffset s us := by
  exact Symbolic.history_eq _ _ _ _ step_agrees

#print axioms step_agrees
#print axioms history_agrees
