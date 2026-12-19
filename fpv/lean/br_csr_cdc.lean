-- SPDX-License-Identifier: Apache-2.0

import Rtl

open Symbolic

set_option linter.unusedVariables false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

#guard inputBits == 149 && nextOffset == 365

-- Each entry is name@offset/width. A dash marks an unused port and ? a free input.
#guard inputLayout ==
  "downstream_clk@0/1 downstream_resp_decerr@1/1 downstream_resp_rdata@2/64 " ++
  "downstream_resp_slverr@66/1 downstream_resp_valid@67/1 downstream_rst@68/1 upstream_clk@69/1 " ++
  "upstream_req_abort@70/1 upstream_req_addr@71/1 upstream_req_privileged@72/1 " ++
  "upstream_req_secure@73/1 upstream_req_valid@74/1 upstream_req_wdata@75/64 " ++
  "upstream_req_write@139/1 upstream_req_wstrb@140/8 upstream_rst@148/1"
#guard outputLayout ==
  "downstream_req_abort@0/1 downstream_req_addr@1/1 downstream_req_privileged@2/1 " ++
  "downstream_req_secure@3/1 downstream_req_valid@4/1 downstream_req_wdata@5/64 " ++
  "downstream_req_write@69/1 downstream_req_wstrb@70/8 upstream_resp_decerr@78/1 " ++
  "upstream_resp_rdata@79/64 upstream_resp_slverr@143/1 upstream_resp_valid@144/1"

/--
CSR clock-domain crossing with DataWidth = 64.
The reference tracks request and response pipelines under independent clock samples.
Downstream clock and reset are bits 0 and 68. Upstream clock and reset are bits 69 and 148.
This two-state model covers sampled digital behavior and excludes analog metastability.

Input bits 0–148 are live ports.
Current state occupies bits 149–557.
The result packs outputs at 0–144, initializers at 145–364 and next state at 365–773.
-/
def expected : Word :=
  -- Select the sampled request state on each rising edge.
  let stage0 := select (band (inv (T.var 155)) (atBit (inputs 0 1))) (inputs 152 3) (inputs 149 3)
  let stage1 := select (band (inv (T.var 158)) (atBit (inputs 0 1))) (inputs 157 1) (inputs 156 1)
  let stage12 := select (band (inv (T.var 487)) (atBit (inputs 69 1))) (inputs 486 1)
    (inputs 485 1)
  let stage18 := select (band (inv (T.var 513)) (atBit (inputs 69 1))) (inputs 512 1)
    (inputs 511 1)
  let stage15 := select (band (inv (T.var 500)) (atBit (inputs 0 1))) (inputs 499 1)
    (inputs 498 1)
  let stage2 := select (band (inv (T.var 311)) (atBit (inputs 69 1))) (inputs 235 76)
    (inputs 159 76)
  let reqInput := (inputs 72 1) ++ (inputs 73 1) ++ (inputs 140 8) ++ (inputs 75 64) ++
    (inputs 71 1) ++ (inputs 139 1)
  let stage20 := select (band (inv (T.var 519)) (atBit (inputs 69 1))) (inputs 518 1)
    (inputs 517 1)
  let stage21 := select (band (inv (T.var 522)) (atBit (inputs 69 1))) (inputs 521 1)
    (inputs 520 1)
  let stage22 := select (band (inv (T.var 525)) (atBit (inputs 69 1))) (inputs 524 1)
    (inputs 523 1)
  let stage17 := select (band (inv (T.var 510)) (atBit (inputs 69 1))) (inputs 509 1)
    (inputs 508 1)
  let stage3 := select (band (inv (T.var 318)) (atBit (inputs 0 1))) (inputs 315 3) (inputs 312 3)
  let stage5 := select (band (inv (T.var 328)) (atBit (inputs 0 1))) (inputs 325 3) (inputs 322 3)

  -- Synchronize request pointers and derive the queue state.
  let reqpopRemote := atBit stage3 2
  let reqpopBlock := atBit stage5 2
  let reqpushLocal := (atBit stage20)
  let reqpushSaved := (atBit stage21)
  let stage6 := select (band (inv (T.var 331)) (atBit (inputs 0 1))) (inputs 330 1) (inputs 329 1)
  let stage4 := select (band (inv (T.var 321)) (atBit (inputs 0 1))) (inputs 320 1) (inputs 319 1)
  let stage19 := select (band (inv (T.var 516)) (atBit (inputs 0 1))) (inputs 515 1)
    (inputs 514 1)
  let stage13 := select (band (inv (T.var 490)) (atBit (inputs 0 1))) (inputs 489 1)
    (inputs 488 1)
  let stage14 := select (band (inv (T.var 497)) (atBit (inputs 69 1))) (inputs 494 3)
    (inputs 491 3)
  let stage16 := select (band (inv (T.var 507)) (atBit (inputs 69 1))) (inputs 504 3)
    (inputs 501 3)
  let reqpushRemote := atBit stage14 2
  let reqpushBlock := atBit stage16 2
  let reqpopLocal := (atBit stage6)
  let reqpopSaved := (atBit stage4)
  let reqpushSeen := mux reqpushBlock reqpushSaved reqpushRemote
  let reqpopSeen := mux reqpopBlock reqpopSaved reqpopRemote

  -- Update the request queue at the two interfaces.
  let reqPut := band (atBit (inputs 74 1)) (inv (bxor reqpushSeen reqpushLocal))
  let reqGet := band (inv (atBit (inputs 68 1))) (bxor reqpopSeen reqpopLocal)
  let reqpushNext := bxor reqpushLocal reqPut
  let reqpopNext := bxor reqpopLocal reqGet

  -- Select the sampled response state on each rising edge.
  let stage7 := select (band (inv (T.var 464)) (atBit (inputs 0 1))) (inputs 398 66)
    (inputs 332 66)
  let respInput := (inputs 1 1) ++ (inputs 66 1) ++ (inputs 2 64)
  let stage28 := select (band (inv (T.var 551)) (atBit (inputs 0 1))) (inputs 550 1)
    (inputs 549 1)
  let stage29 := select (band (inv (T.var 554)) (atBit (inputs 0 1))) (inputs 553 1)
    (inputs 552 1)
  let stage30 := select (band (inv (T.var 557)) (atBit (inputs 0 1))) (inputs 556 1)
    (inputs 555 1)
  let stage26 := select (band (inv (T.var 545)) (atBit (inputs 0 1))) (inputs 544 1)
    (inputs 543 1)
  let stage8 := select (band (inv (T.var 471)) (atBit (inputs 69 1))) (inputs 468 3)
    (inputs 465 3)
  let stage10 := select (band (inv (T.var 481)) (atBit (inputs 69 1))) (inputs 478 3)
    (inputs 475 3)

  -- Synchronize response pointers and derive the queue state.
  let resppopRemote := atBit stage8 2
  let resppopBlock := atBit stage10 2
  let resppushLocal := (atBit stage28)
  let resppushSaved := (atBit stage29)
  let stage11 := select (band (inv (T.var 484)) (atBit (inputs 69 1))) (inputs 483 1)
    (inputs 482 1)
  let stage9 := select (band (inv (T.var 474)) (atBit (inputs 69 1))) (inputs 473 1)
    (inputs 472 1)
  let stage27 := select (band (inv (T.var 548)) (atBit (inputs 69 1))) (inputs 547 1)
    (inputs 546 1)
  let stage23 := select (band (inv (T.var 528)) (atBit (inputs 69 1))) (inputs 527 1)
    (inputs 526 1)
  let stage24 := select (band (inv (T.var 535)) (atBit (inputs 0 1))) (inputs 532 3)
    (inputs 529 3)
  let stage25 := select (band (inv (T.var 542)) (atBit (inputs 0 1))) (inputs 539 3)
    (inputs 536 3)
  let resppushRemote := atBit stage24 2
  let resppushBlock := atBit stage25 2
  let resppopLocal := (atBit stage11)
  let resppopSaved := (atBit stage9)
  let resppushSeen := mux resppushBlock resppushSaved resppushRemote
  let resppopSeen := mux resppopBlock resppopSaved resppopRemote

  -- Update the response queue at the two interfaces.
  let respPut := band (atBit (inputs 67 1)) (inv (bxor resppushSeen resppushLocal))
  let respGet := band (inv (atBit (inputs 148 1))) (bxor resppopSeen resppopLocal)
  let resppushNext := bxor resppushLocal respPut
  let resppopNext := bxor resppopLocal respGet

  -- Output ports, least significant bit first.
  ([bxor (atBit stage0 2) (atBit stage1)]) ++  -- [0] downstream_req_abort
    (List.zipWith band (slice stage2 74 1) (List.replicate 1 reqGet)) ++  -- [1] downstream_req_addr
    (List.zipWith band (slice stage2 0 1) (List.replicate 1 reqGet)) ++  -- [2] downstream_req_privileged
    (List.zipWith band (slice stage2 1 1) (List.replicate 1 reqGet)) ++  -- [3] downstream_req_secure
    ([reqGet]) ++  -- [4] downstream_req_valid
    (List.zipWith band (slice stage2 10 64) (List.replicate 64 reqGet)) ++  -- [68:5] downstream_req_wdata
    (List.zipWith band (slice stage2 75 1) (List.replicate 1 reqGet)) ++  -- [69] downstream_req_write
    (List.zipWith band (slice stage2 2 8) (List.replicate 8 reqGet)) ++  -- [77:70] downstream_req_wstrb
    (List.zipWith band (slice stage7 0 1) (List.replicate 1 respGet)) ++  -- [78] upstream_resp_decerr
    (List.zipWith band (slice stage7 2 64) (List.replicate 64 respGet)) ++  -- [142:79] upstream_resp_rdata
    (List.zipWith band (slice stage7 1 1) (List.replicate 1 respGet)) ++  -- [143] upstream_resp_slverr
    ([respGet]) ++  -- [144] upstream_resp_valid
  -- Initializer values, least significant bit first.
    (constant 3 0) ++  -- [147:145]
    ([.const true]) ++  -- [148]
    (constant 1 0) ++  -- [149]
    ([.const true]) ++  -- [150]
    (constant 76 0) ++  -- [226:151]
    ([.const true]) ++  -- [227]
    (constant 3 0) ++  -- [230:228]
    ([.const true]) ++  -- [231]
    (constant 1 0) ++  -- [232]
    ([.const true]) ++  -- [233]
    (constant 3 0) ++  -- [236:234]
    ([.const true]) ++  -- [237]
    (constant 1 0) ++  -- [238]
    ([.const true]) ++  -- [239]
    (constant 66 0) ++  -- [305:240]
    ([.const true]) ++  -- [306]
    (constant 3 0) ++  -- [309:307]
    ([.const true]) ++  -- [310]
    (constant 1 0) ++  -- [311]
    ([.const true]) ++  -- [312]
    (constant 3 0) ++  -- [315:313]
    ([.const true]) ++  -- [316]
    (constant 1 0) ++  -- [317]
    ([.const true]) ++  -- [318]
    (constant 1 0) ++  -- [319]
    ([.const true]) ++  -- [320]
    (constant 1 0) ++  -- [321]
    ([.const true]) ++  -- [322]
    (constant 3 0) ++  -- [325:323]
    ([.const true]) ++  -- [326]
    (constant 1 0) ++  -- [327]
    ([.const true]) ++  -- [328]
    (constant 3 0) ++  -- [331:329]
    ([.const true]) ++  -- [332]
    (constant 1 0) ++  -- [333]
    ([.const true]) ++  -- [334]
    (constant 1 0) ++  -- [335]
    ([.const true]) ++  -- [336]
    (constant 1 0) ++  -- [337]
    ([.const true]) ++  -- [338]
    (constant 1 0) ++  -- [339]
    ([.const true]) ++  -- [340]
    (constant 1 0) ++  -- [341]
    ([.const true]) ++  -- [342]
    (constant 1 0) ++  -- [343]
    ([.const true]) ++  -- [344]
    (constant 1 0) ++  -- [345]
    ([.const true]) ++  -- [346]
    (constant 3 0) ++  -- [349:347]
    ([.const true]) ++  -- [350]
    (constant 3 0) ++  -- [353:351]
    ([.const true]) ++  -- [354]
    (constant 1 0) ++  -- [355]
    ([.const true]) ++  -- [356]
    (constant 1 0) ++  -- [357]
    ([.const true]) ++  -- [358]
    (constant 1 0) ++  -- [359]
    ([.const true]) ++  -- [360]
    (constant 1 0) ++  -- [361]
    ([.const true]) ++  -- [362]
    (constant 1 0) ++  -- [363]
    ([.const true]) ++  -- [364]
  -- Next state, least significant bit first.
    (stage0) ++  -- [367:365]
    ([(atBit stage12)] ++ slice stage0 0 2) ++  -- [370:368]
    ([(atBit (inputs 0 1))]) ++  -- [371]
    (stage1) ++  -- [372]
    ([atBit stage0 2]) ++  -- [373]
    ([(atBit (inputs 0 1))]) ++  -- [374]
    (stage2) ++  -- [450:375]
    (select (band reqPut (inv (atBit (inputs 148 1)))) reqInput stage2) ++  -- [526:451]
    ([(atBit (inputs 69 1))]) ++  -- [527]
    (stage3) ++  -- [530:528]
    ([(atBit stage17)] ++ slice stage3 0 2) ++  -- [533:531]
    ([(atBit (inputs 0 1))]) ++  -- [534]
    (stage4) ++  -- [535]
    ([band (inv (atBit (inputs 68 1))) reqpopSeen]) ++  -- [536]
    ([(atBit (inputs 0 1))]) ++  -- [537]
    (stage5) ++  -- [540:538]
    ([(atBit stage18)] ++ slice stage5 0 2) ++  -- [543:541]
    ([(atBit (inputs 0 1))]) ++  -- [544]
    (stage6) ++  -- [545]
    ([band (inv (atBit (inputs 68 1))) reqpopNext]) ++  -- [546]
    ([(atBit (inputs 0 1))]) ++  -- [547]
    (stage7) ++  -- [613:548]
    (select (band respPut (inv (atBit (inputs 68 1)))) respInput stage7) ++  -- [679:614]
    ([(atBit (inputs 0 1))]) ++  -- [680]
    (stage8) ++  -- [683:681]
    ([(atBit stage26)] ++ slice stage8 0 2) ++  -- [686:684]
    ([(atBit (inputs 69 1))]) ++  -- [687]
    (stage9) ++  -- [688]
    ([band (inv (atBit (inputs 148 1))) resppopSeen]) ++  -- [689]
    ([(atBit (inputs 69 1))]) ++  -- [690]
    (stage10) ++  -- [693:691]
    ([(atBit stage15)] ++ slice stage10 0 2) ++  -- [696:694]
    ([(atBit (inputs 69 1))]) ++  -- [697]
    (stage11) ++  -- [698]
    ([band (inv (atBit (inputs 148 1))) resppopNext]) ++  -- [699]
    ([(atBit (inputs 69 1))]) ++  -- [700]
    (stage12) ++  -- [701]
    ([band (inv (atBit (inputs 148 1))) (bxor (atBit stage12) (atBit (inputs 70 1)))]) ++  -- [702]
    ([(atBit (inputs 69 1))]) ++  -- [703]
    (stage13) ++  -- [704]
    (stage19) ++  -- [705]
    ([(atBit (inputs 0 1))]) ++  -- [706]
    (stage14) ++  -- [709:707]
    ([(atBit stage13)] ++ slice stage14 0 2) ++  -- [712:710]
    ([(atBit (inputs 69 1))]) ++  -- [713]
    (stage15) ++  -- [714]
    ((inputs 68 1)) ++  -- [715]
    ([(atBit (inputs 0 1))]) ++  -- [716]
    (stage16) ++  -- [719:717]
    ([(atBit stage15)] ++ slice stage16 0 2) ++  -- [722:720]
    ([(atBit (inputs 69 1))]) ++  -- [723]
    (stage17) ++  -- [724]
    (stage22) ++  -- [725]
    ([(atBit (inputs 69 1))]) ++  -- [726]
    (stage18) ++  -- [727]
    ((inputs 148 1)) ++  -- [728]
    ([(atBit (inputs 69 1))]) ++  -- [729]
    (stage19) ++  -- [730]
    ([reqpopNext]) ++  -- [731]
    ([(atBit (inputs 0 1))]) ++  -- [732]
    (stage20) ++  -- [733]
    ([band (inv (atBit (inputs 148 1))) reqpushNext]) ++  -- [734]
    ([(atBit (inputs 69 1))]) ++  -- [735]
    (stage21) ++  -- [736]
    ([band (inv (atBit (inputs 148 1))) reqpushSeen]) ++  -- [737]
    ([(atBit (inputs 69 1))]) ++  -- [738]
    (stage22) ++  -- [739]
    ([reqpushNext]) ++  -- [740]
    ([(atBit (inputs 69 1))]) ++  -- [741]
    (stage23) ++  -- [742]
    (stage27) ++  -- [743]
    ([(atBit (inputs 69 1))]) ++  -- [744]
    (stage24) ++  -- [747:745]
    ([(atBit stage23)] ++ slice stage24 0 2) ++  -- [750:748]
    ([(atBit (inputs 0 1))]) ++  -- [751]
    (stage25) ++  -- [754:752]
    ([(atBit stage18)] ++ slice stage25 0 2) ++  -- [757:755]
    ([(atBit (inputs 0 1))]) ++  -- [758]
    (stage26) ++  -- [759]
    (stage30) ++  -- [760]
    ([(atBit (inputs 0 1))]) ++  -- [761]
    (stage27) ++  -- [762]
    ([resppopNext]) ++  -- [763]
    ([(atBit (inputs 69 1))]) ++  -- [764]
    (stage28) ++  -- [765]
    ([band (inv (atBit (inputs 68 1))) resppushNext]) ++  -- [766]
    ([(atBit (inputs 0 1))]) ++  -- [767]
    (stage29) ++  -- [768]
    ([band (inv (atBit (inputs 68 1))) resppushSeen]) ++  -- [769]
    ([(atBit (inputs 0 1))]) ++  -- [770]
    (stage30) ++  -- [771]
    ([resppushNext]) ++  -- [772]
    ([(atBit (inputs 0 1))])  -- [773]

/-- The RTL and reference agree on every output and next-state bit for every assignment. -/
theorem step_agrees : ∀ e, values e rtl = values e expected := by
  exact Symbolic.sound 24 rtl expected (by decide +kernel)

/-- Agreement extends to every finite input history from a common initial state. -/
theorem history_agrees :
    ∀ s us, history rtl inputBits nextOffset s us = history expected inputBits nextOffset s us := by
  exact Symbolic.history_eq _ _ _ _ step_agrees

#print axioms step_agrees
#print axioms history_agrees
