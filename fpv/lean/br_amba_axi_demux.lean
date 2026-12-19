-- SPDX-License-Identifier: Apache-2.0

import Rtl

open Symbolic

set_option linter.unusedVariables false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

#guard inputBits == 208 && nextOffset == 268

-- Each entry is name@offset/width. A dash marks an unused port and ? a free input.
#guard inputLayout ==
  "clk@-/1 downstream_arready@0/2 downstream_awready@2/2 downstream_bid@4/2 " ++
  "downstream_bresp@6/4 downstream_buser@10/2 downstream_bvalid@12/2 downstream_rdata@14/64 " ++
  "downstream_rid@78/2 downstream_rlast@80/2 downstream_rresp@82/4 downstream_ruser@86/2 " ++
  "downstream_rvalid@88/2 downstream_wready@90/2 rst@92/1 upstream_ar_sub_select@93/1 " ++
  "upstream_araddr@94/12 upstream_arburst@106/2 upstream_arcache@108/4 upstream_arid@112/1 " ++
  "upstream_arlen@113/8 upstream_arprot@121/3 upstream_arsize@124/3 upstream_aruser@127/1 " ++
  "upstream_arvalid@128/1 upstream_aw_sub_select@129/1 upstream_awaddr@130/12 " ++
  "upstream_awburst@142/2 upstream_awcache@144/4 upstream_awid@148/1 upstream_awlen@149/8 " ++
  "upstream_awprot@157/3 upstream_awsize@160/3 upstream_awuser@163/1 upstream_awvalid@164/1 " ++
  "upstream_bready@165/1 upstream_rready@166/1 upstream_wdata@167/32 upstream_wlast@199/1 " ++
  "upstream_wstrb@200/4 upstream_wuser@204/1 upstream_wvalid@205/1 ?@206/1 ?@207/1"
#guard outputLayout ==
  "downstream_araddr@0/24 downstream_arburst@24/4 downstream_arcache@28/8 downstream_arid@36/2 " ++
  "downstream_arlen@38/16 downstream_arprot@54/6 downstream_arsize@60/6 downstream_aruser@66/2 " ++
  "downstream_arvalid@68/2 downstream_awaddr@70/24 downstream_awburst@94/4 " ++
  "downstream_awcache@98/8 downstream_awid@106/2 downstream_awlen@108/16 " ++
  "downstream_awprot@124/6 downstream_awsize@130/6 downstream_awuser@136/2 " ++
  "downstream_awvalid@138/2 downstream_bready@140/2 downstream_rready@142/2 " ++
  "downstream_wdata@144/64 downstream_wlast@208/2 downstream_wstrb@210/8 downstream_wuser@218/2 " ++
  "downstream_wvalid@220/2 upstream_arready@222/1 upstream_awready@223/1 upstream_bid@224/1 " ++
  "upstream_bresp@225/2 upstream_buser@227/1 upstream_bvalid@228/1 upstream_rdata@229/32 " ++
  "upstream_rid@261/1 upstream_rlast@262/1 upstream_rresp@263/2 upstream_ruser@265/1 " ++
  "upstream_rvalid@266/1 upstream_wready@267/1"

/--
Two-way AXI demultiplexer with SingleIdOnly = 1 and one outstanding read and write per ID.
RegisterDownstreamAxOutputs and RegisterDownstreamWOutputs are both zero.
The reference selects the destination, routes replies, and pairs write data with its address.
Reset is bit 92. The AR and AW destination selectors are bits 93 and 129.

Input bits 0–205 are live ports. Bits 206–207 are unconstrained synthesis choices.
Current state occupies bits 208–522.
The result packs outputs at bits 0–267 and next state at 268–582.
-/
def expected : Word :=
  let reset := (atBit (inputs 92 1))
  let run := inv reset

  -- Route read requests and select the returning read beat.
  let arIncoming := (inputs 127 1) ++ (inputs 121 3) ++ (inputs 108 4) ++ (inputs 106 2) ++
    (inputs 124 3) ++ (inputs 113 8) ++ (inputs 94 12) ++ (inputs 93 1) ++ (inputs 112 1)
  let arOpen := (T.var 243)
  let arOffer := (atBit (inputs 128 1))
  let arValid := bor (inv arOpen) arOffer
  let arRequest := select arOpen arIncoming (inputs 208 35)
  let arPort := atBit arRequest 33
  let arID := atBit arRequest 34
  let arTokenRoom := (T.const true)
  let arFree0 := inv (reduction (inputs 244 1))
  let arEligible0 := band (band arValid (lt (inputs 244 1) (constant 1 1))) (bor (inv
    (bxor arPort (T.var 245))) arFree0)
  let arTrack := arEligible0
  let arDispatch := band arTrack arTokenRoom
  let arSelected := band arDispatch arPort
  let arSpace0 := (atBit (inputs 0 2) 0)
  let arSend0 := band arDispatch (inv arPort)
  let arSpace1 := (atBit (inputs 0 2) 1)
  let arSend1 := band arDispatch arPort
  let arReady := mux arSelected arSpace1 arSpace0
  let arToken := band arReady arTrack
  let arIssue := band arToken arTokenRoom
  let arRoom := bor (atBit (inputs 166 1)) (inv (T.var 417))
  let arLocked := reduction (inputs 419 2)
  let arFirst := (T.var 421)
  let arIn0 := slice (inputs 80 2) 0 1 ++ slice (inputs 82 4) 0 2 ++ slice (inputs 14 64) 0 32 ++
    slice (inputs 86 2) 0 1 ++ slice (inputs 78 2) 0 1
  let arPacket0 := select (T.var 287) arIn0 (inputs 422 37)
  let arPayload0 := arPacket0
  let arRx0 := atBit (inputs 88 2) 0
  let arWant0 := band (bor (inv (T.var 287)) arRx0) arRoom
  let arIn1 := slice (inputs 80 2) 1 1 ++ slice (inputs 82 4) 2 2 ++
    slice (inputs 14 64) 32 32 ++ slice (inputs 86 2) 1 1 ++ slice (inputs 78 2) 1 1
  let arPacket1 := select (T.var 288) arIn1 (inputs 459 37)
  let arPayload1 := arPacket1
  let arRx1 := atBit (inputs 88 2) 1
  let arWant1 := band (bor (inv (T.var 288)) arRx1) arRoom
  let arWin0 := band arWant0 (bor (inv arWant1) arFirst)
  let arWin1 := band arWant1 (bor (inv arWant0) (inv arFirst))
  let arGrant := select arLocked (inputs 419 2) [arWin0,arWin1]
  let arResponse := List.zipWith bor (gate (atBit arGrant) arPayload0) (gate
    (atBit arGrant 1) arPayload1)
  let arFill := reduction (List.zipWith band [arWant0,arWant1] arGrant)
  let arRetire := band arFill (atBit arResponse)
  let arReturned := atBit arResponse 36
  let arTake0 := band (atBit arGrant 0) arRoom
  let arHold0 := band (atBit arGrant 0) (inv (band arWant0 (atBit arPayload0)))
  let arTake1 := band (atBit arGrant 1) arRoom
  let arHold1 := band (atBit arGrant 1) (inv (band arWant1 (atBit arPayload1)))
  let arBalance0 := minus (plus (inputs 244 1) ([arIssue] ++ constant 0 0)) ([arRetire] ++
    constant 0 0)

  -- Route write addresses and select the write response.
  let awIncoming := (inputs 163 1) ++ (inputs 157 3) ++ (inputs 144 4) ++ (inputs 142 2) ++
    (inputs 160 3) ++ (inputs 149 8) ++ (inputs 130 12) ++ (inputs 129 1) ++ (inputs 148 1)
  let awOpen := (T.var 281)
  let awOffer := (atBit (inputs 164 1))
  let awValid := bor (inv awOpen) awOffer
  let awRequest := select awOpen awIncoming (inputs 246 35)
  let awPort := atBit awRequest 33
  let awID := atBit awRequest 34
  let awTokenRoom := (inv (T.var 284))
  let awFree0 := inv (reduction (inputs 282 1))
  let awEligible0 := band (band awValid (lt (inputs 282 1) (constant 1 1))) (bor (inv
    (bxor awPort (T.var 283))) awFree0)
  let awTrack := awEligible0
  let awDispatch := band awTrack awTokenRoom
  let awSelected := band awDispatch awPort
  let awSpace0 := (atBit (inputs 2 2) 0)
  let awSend0 := band awDispatch (inv awPort)
  let awSpace1 := (atBit (inputs 2 2) 1)
  let awSend1 := band awDispatch awPort
  let awReady := mux awSelected awSpace1 awSpace0
  let awToken := band awReady awTrack
  let awIssue := band awToken awTokenRoom
  let awRoom := bor (atBit (inputs 165 1)) (inv (T.var 379))
  let awLocked := reduction (inputs 496 2)
  let awFirst := (T.var 498)
  let awIn0 := slice (inputs 6 4) 0 2 ++ slice (inputs 10 2) 0 1 ++ slice (inputs 4 2) 0 1
  let awPacket0 := select (T.var 285) awIn0 (inputs 499 4)
  let awPayload0 := [T.const true] ++ awPacket0
  let awRx0 := atBit (inputs 12 2) 0
  let awWant0 := band (bor (inv (T.var 285)) awRx0) awRoom
  let awIn1 := slice (inputs 6 4) 2 2 ++ slice (inputs 10 2) 1 1 ++ slice (inputs 4 2) 1 1
  let awPacket1 := select (T.var 286) awIn1 (inputs 503 4)
  let awPayload1 := [T.const true] ++ awPacket1
  let awRx1 := atBit (inputs 12 2) 1
  let awWant1 := band (bor (inv (T.var 286)) awRx1) awRoom
  let awWin0 := band awWant0 (bor (inv awWant1) awFirst)
  let awWin1 := band awWant1 (bor (inv awWant0) (inv awFirst))
  let awGrant := select awLocked (inputs 496 2) [awWin0,awWin1]
  let awResponse := List.zipWith bor (gate (atBit awGrant) awPayload0) (gate
    (atBit awGrant 1) awPayload1)
  let awFill := reduction (List.zipWith band [awWant0,awWant1] awGrant)
  let awRetire := band awFill (atBit awResponse)
  let awReturned := atBit awResponse 4
  let awTake0 := band (atBit awGrant 0) awRoom
  let awHold0 := band (atBit awGrant 0) (inv (band awWant0 (atBit awPayload0)))
  let awTake1 := band (atBit awGrant 1) awRoom
  let awHold1 := band (atBit awGrant 1) (inv (band awWant1 (atBit awPayload1)))
  let awBalance0 := minus (plus (inputs 282 1) ([awIssue] ++ constant 0 0)) ([awRetire] ++
    constant 0 0)

  -- Queue write data and destination tags separately.
  let wPush := (inputs 199 1) ++ (inputs 200 4) ++ (inputs 167 32) ++ (inputs 204 1)
  let tagPush := [awPort]
  let wValid := bor (inv (T.var 366)) (atBit (inputs 205 1))
  let wStored := (List.range 2).foldl (fun result j =>
    select (sameWord (inputs 365 1) (constant 1 j)) (slice (inputs 289 76) (j*38) 38) result)
    (constant 38 0)
  let wHead := select (T.var 366) wPush wStored
  let wPut := band (inv (T.var 418)) (atBit (inputs 205 1))
  let tagValid := bor (inv (T.var 367)) awToken
  let tagStored := (List.range 4).foldl (fun result j =>
    select (sameWord (inputs 372 2) (constant 2 j)) (slice (inputs 368 4) (j*1) 1) result)
    (constant 1 0)
  let tagHead := select (T.var 367) tagPush tagStored
  let tagPut := band (inv (T.var 284)) awToken
  let dest := band tagValid (atBit tagHead)
  let dstRoom := mux dest (atBit (inputs 90 2) 1) (atBit (inputs 90 2))
  let wReady := band dstRoom tagValid
  let tagReady := band (band dstRoom wValid) (atBit wHead)
  let wOffer := band wValid tagValid

  -- Advance the write data queue.
  let wTake := band wReady wValid
  let wMove := bor wPut wTake
  let wWrite := band wPut (inv (band (T.var 366) wReady))
  let wRead := band wTake (inv (T.var 366))
  let wReadNext := gate run (plus (inputs 509 1) ([wRead] ++ constant 0 0))
  let wWriteNext := gate run (plus (inputs 512 1) ([wWrite] ++ constant 0 0))
  let wEnq := [wPut] ++ constant 1 0
  let wDeq := [wTake] ++ constant 1 0
  let wLevel := minus (plus (inputs 507 2) wEnq) wDeq
  let wFree := minus (plus (inputs 510 2) wDeq) wEnq

  -- Advance the destination queue.
  let tagTake := band tagReady tagValid
  let tagMove := bor tagPut tagTake
  let tagWrite := band tagPut (inv (band (T.var 367) tagReady))
  let tagRead := band tagTake (inv (T.var 367))
  let tagReadNext := gate run (plus (inputs 516 2) ([tagRead] ++ constant 1 0))
  let tagWriteNext := gate run (plus (inputs 521 2) ([tagWrite] ++ constant 1 0))
  let tagEnq := [tagPut] ++ constant 2 0
  let tagDeq := [tagTake] ++ constant 2 0
  let tagLevel := minus (plus (inputs 513 3) tagEnq) tagDeq
  let tagFree := minus (plus (inputs 518 3) tagDeq) tagEnq

  -- Output ports, least significant bit first.
  (slice arRequest 21 12 ++ slice arRequest 21 12) ++  -- [23:0] downstream_araddr
    (slice arRequest 8 2 ++ slice arRequest 8 2) ++  -- [27:24] downstream_arburst
    (slice arRequest 4 4 ++ slice arRequest 4 4) ++  -- [35:28] downstream_arcache
    ([arID,arID]) ++  -- [37:36] downstream_arid
    (slice arRequest 13 8 ++ slice arRequest 13 8) ++  -- [53:38] downstream_arlen
    (slice arRequest 1 3 ++ slice arRequest 1 3) ++  -- [59:54] downstream_arprot
    (slice arRequest 10 3 ++ slice arRequest 10 3) ++  -- [65:60] downstream_arsize
    (slice arRequest 0 1 ++ slice arRequest 0 1) ++  -- [67:66] downstream_aruser
    ([arSend0,arSend1]) ++  -- [69:68] downstream_arvalid
    (slice awRequest 21 12 ++ slice awRequest 21 12) ++  -- [93:70] downstream_awaddr
    (slice awRequest 8 2 ++ slice awRequest 8 2) ++  -- [97:94] downstream_awburst
    (slice awRequest 4 4 ++ slice awRequest 4 4) ++  -- [105:98] downstream_awcache
    ([awID,awID]) ++  -- [107:106] downstream_awid
    (slice awRequest 13 8 ++ slice awRequest 13 8) ++  -- [123:108] downstream_awlen
    (slice awRequest 1 3 ++ slice awRequest 1 3) ++  -- [129:124] downstream_awprot
    (slice awRequest 10 3 ++ slice awRequest 10 3) ++  -- [135:130] downstream_awsize
    (slice awRequest 0 1 ++ slice awRequest 0 1) ++  -- [137:136] downstream_awuser
    ([awSend0,awSend1]) ++  -- [139:138] downstream_awvalid
    ([(T.var 285), (T.var 286)]) ++  -- [141:140] downstream_bready
    ([(T.var 287), (T.var 288)]) ++  -- [143:142] downstream_rready
    (slice wHead 5 32 ++ slice wHead 5 32) ++  -- [207:144] downstream_wdata
    (slice wHead 0 1 ++ slice wHead 0 1) ++  -- [209:208] downstream_wlast
    (slice wHead 1 4 ++ slice wHead 1 4) ++  -- [217:210] downstream_wstrb
    (slice wHead 37 1 ++ slice wHead 37 1) ++  -- [219:218] downstream_wuser
    ([band wOffer (inv dest),band wOffer dest]) ++  -- [221:220] downstream_wvalid
    ([arOpen]) ++  -- [222] upstream_arready
    ([awOpen]) ++  -- [223] upstream_awready
    (slice (inputs 374 5) 4 1) ++  -- [224] upstream_bid
    (slice (inputs 374 5) 1 2) ++  -- [226:225] upstream_bresp
    (slice (inputs 374 5) 3 1) ++  -- [227] upstream_buser
    ([(T.var 379)]) ++  -- [228] upstream_bvalid
    (slice (inputs 380 37) 3 32) ++  -- [260:229] upstream_rdata
    (slice (inputs 380 37) 36 1) ++  -- [261] upstream_rid
    ([atBit (inputs 380 37)]) ++  -- [262] upstream_rlast
    (slice (inputs 380 37) 1 2) ++  -- [264:263] upstream_rresp
    (slice (inputs 380 37) 35 1) ++  -- [265] upstream_ruser
    ([(T.var 417)]) ++  -- [266] upstream_rvalid
    ([inv (T.var 418)]) ++  -- [267] upstream_wready
  -- Next state, least significant bit first.
    (select (band (band (inv arIssue) arOpen) arOffer) arIncoming (inputs 208 35)) ++  -- [302:268]
    ([bor reset (bor arIssue (band arOpen (inv arOffer)))]) ++  -- [303]
    (gate run arBalance0) ++  -- [304]
    ([mux (band arEligible0 arFree0) arPort (T.var 245)]) ++  -- [305]
    (select (band (band (inv awIssue) awOpen) awOffer) awIncoming (inputs 246 35)) ++  -- [340:306]
    ([bor reset (bor awIssue (band awOpen (inv awOffer)))]) ++  -- [341]
    (gate run awBalance0) ++  -- [342]
    ([mux (band awEligible0 awFree0) awPort (T.var 283)]) ++  -- [343]
    ([mux reset (T.const false) (mux tagMove (inv (reduction tagFree)) (T.var 284))]) ++  -- [344]
    ([bor reset (bor awTake0 (band (T.var 285) (inv awRx0)))]) ++  -- [345]
    ([bor reset (bor awTake1 (band (T.var 286) (inv awRx1)))]) ++  -- [346]
    ([bor reset (bor arTake0 (band (T.var 287) (inv arRx0)))]) ++  -- [347]
    ([bor reset (bor arTake1 (band (T.var 288) (inv arRx1)))]) ++  -- [348]
    ((List.range 2).flatMap (fun j => select (band wWrite (sameWord (inputs 512 1)
      (constant 1 j))) wPush (slice (inputs 289 76) (j*38) 38))) ++  -- [424:349]
    (wReadNext) ++  -- [425]
    ([mux reset (T.const true) (mux wMove (inv (reduction wLevel)) (T.var 366))]) ++  -- [426]
    ([mux reset (T.const true) (mux tagMove (inv (reduction tagLevel)) (T.var 367))]) ++  -- [427]
    ((List.range 4).flatMap (fun j => select (band tagWrite (sameWord (inputs 521 2)
      (constant 2 j))) tagPush (slice (inputs 368 4) (j*1) 1))) ++  -- [431:428]
    (tagReadNext) ++  -- [433:432]
    (select awFill awResponse (inputs 374 5)) ++  -- [438:434]
    ([band run (bor awFill (inv awRoom))]) ++  -- [439]
    (select arFill arResponse (inputs 380 37)) ++  -- [476:440]
    ([band run (bor arFill (inv arRoom))]) ++  -- [477]
    ([mux reset (T.const false) (mux wMove (inv (reduction wFree)) (T.var 418))]) ++  -- [478]
    (gate run [arHold0,arHold1]) ++  -- [480:479]
    ([bor reset (mux (band (inv arLocked) (bor arWant0 arWant1)) arWin1 arFirst)]) ++  -- [481]
    (select (band (band (inv arTake0) (T.var 287)) arRx0) arIn0 (inputs 422 37)) ++  -- [518:482]
    (select (band (band (inv arTake1) (T.var 288)) arRx1) arIn1 (inputs 459 37)) ++  -- [555:519]
    (gate run [awHold0,awHold1]) ++  -- [557:556]
    ([bor reset (mux (band (inv awLocked) (bor awWant0 awWant1)) awWin1 awFirst)]) ++  -- [558]
    (select (band (band (inv awTake0) (T.var 285)) awRx0) awIn0 (inputs 499 4)) ++  -- [562:559]
    (select (band (band (inv awTake1) (T.var 286)) awRx1) awIn1 (inputs 503 4)) ++  -- [566:563]
    (select reset (constant 2 0) wLevel) ++  -- [568:567]
    (wReadNext) ++  -- [569]
    (select reset (constant 2 2) wFree) ++  -- [571:570]
    (wWriteNext) ++  -- [572]
    (select reset (constant 3 0) tagLevel) ++  -- [575:573]
    (tagReadNext) ++  -- [577:576]
    (select reset (constant 3 4) tagFree) ++  -- [580:578]
    (tagWriteNext)  -- [582:581]

/-- The RTL and reference agree on every output and next-state bit for every assignment. -/
theorem step_agrees : ∀ e, values e rtl = values e expected := by
  exact Symbolic.sound 24 rtl expected (by decide +kernel)

/-- Agreement extends to every finite input history from a common initial state. -/
theorem history_agrees :
    ∀ s us, history rtl inputBits nextOffset s us = history expected inputBits nextOffset s us := by
  exact Symbolic.history_eq _ _ _ _ step_agrees

#print axioms step_agrees
#print axioms history_agrees
