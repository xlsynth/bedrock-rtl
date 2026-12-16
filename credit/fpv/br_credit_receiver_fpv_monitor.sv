// SPDX-License-Identifier: Apache-2.0


// br_credit_receiver FPV checks

`include "br_asserts.svh"
`include "br_registers.svh"
`include "br_fv.svh"

module br_credit_receiver_fpv_monitor #(
    parameter int NumFlows = 1,
    parameter int Width = 1,
    parameter int MaxCredit = 1,
    parameter bit RegisterPushOutputs = 0,
    parameter int PushCreditMaxChange = 1,
    parameter int PopCreditMaxChange = 1,
    parameter bit EnableAssertFinalNotValid = 1,
    parameter bit EnableAssertPushValidInReset = 1,
    localparam int CounterWidth = $clog2(MaxCredit + 1),
    localparam int PushCreditWidth = $clog2(PushCreditMaxChange + 1),
    localparam int PopCreditChangeWidth = $clog2(PopCreditMaxChange + 1)
) (
    input logic clk,
    input logic rst,

    // Credit/valid push interface.
    input logic push_sender_in_reset,
    input logic push_receiver_in_reset,
    input logic push_credit_stall,
    input logic [PushCreditWidth-1:0] push_credit,
    input logic [NumFlows-1:0] push_valid,
    input logic [NumFlows-1:0][Width-1:0] push_data,

    // Credit/valid pop interface.
    input logic [PopCreditChangeWidth-1:0]            pop_credit,
    input logic [            NumFlows-1:0]            pop_valid,
    input logic [            NumFlows-1:0][Width-1:0] pop_data,

    // Reset value for the credit counter
    input logic [CounterWidth-1:0] credit_initial,
    // Dynamically withhold credits from circulation
    input logic [CounterWidth-1:0] credit_withhold,
    // Credit counter state before increment/decrement/withhold.
    input logic [CounterWidth-1:0] credit_count,
    // Dynamic amount of available credit.
    input logic [CounterWidth-1:0] credit_available
);

  // ----------FV modeling code----------
  localparam int N = NumFlows == 1 ? 1 : $clog2(NumFlows);
  logic [N-1:0] fv_flow;
  `BR_ASSUME(fv_flow_legal_a, $stable(fv_flow) && fv_flow < NumFlows)

  logic fv_rst;
  logic [NumFlows-1:0] fv_push_valid;
  logic [CounterWidth-1:0] fv_push_credit_cnt;
  logic [CounterWidth-1:0] fv_pop_credit_cnt;
  logic [CounterWidth-1:0] fv_max_credit;

  assign fv_rst = rst | push_sender_in_reset;
  // Only reset-gated valids represent accepted transfers in either checking mode.
  assign fv_push_valid = push_valid & {NumFlows{!fv_rst}};
  `BR_REGX(fv_push_credit_cnt, fv_push_credit_cnt + push_credit - $countones(fv_push_valid), clk,
           fv_rst)
  // The attached buffer shares only local rst. Its credits can still return
  // while the sender is in reset, until the buffer itself is reset.
  `BR_REGI(fv_pop_credit_cnt, fv_pop_credit_cnt + pop_credit - $countones(pop_valid),
           credit_initial)
  `BR_REGI(fv_max_credit, fv_max_credit, credit_initial)

  // ----------FV assumptions----------
  `BR_ASSUME(credit_withhold_a, credit_withhold <= MaxCredit)
  `BR_ASSUME(credit_withhold_liveness_a, s_eventually (credit_withhold < fv_max_credit))
  `BR_ASSUME(no_spurious_push_valid_a, fv_push_credit_cnt + push_credit >= $countones(fv_push_valid
                                                                                         ))
  `BR_ASSUME(no_spurious_pop_credit_a, (fv_max_credit - fv_pop_credit_cnt + $countones(pop_valid)
             ) >= pop_credit)
  if (!RegisterPushOutputs) begin : gen_unregistered_push_credit
    // A buffer may bypass a flit using a previously issued credit. It cannot
    // return a credit issued combinationally in this same cycle.
    logic [CounterWidth-1:0] fv_outstanding;
    `BR_REGX(fv_outstanding, fv_outstanding + push_credit - pop_credit, clk, fv_rst)
    `BR_ASSUME(no_same_cycle_credit_round_trip_a, !fv_rst |-> pop_credit <= fv_outstanding)
  end
  `BR_ASSUME(legal_pop_credit_a, pop_credit <= PopCreditMaxChange)

  // ----------FV assertions----------
  `BR_ASSERT(legal_push_credit_a, push_credit <= PushCreditMaxChange)
  `BR_ASSERT(fv_credit_sanity_a, fv_push_credit_cnt <= fv_max_credit)
  `BR_ASSERT(push_credit_deadlock_a,
             |fv_push_valid && (push_credit == 'd0) |-> s_eventually (fv_push_credit_cnt != 'd0))
  `BR_ASSERT(pop_valid_passthru_a, pop_valid == fv_push_valid)
  `BR_ASSERT(no_spurious_pop_valid_a, (fv_pop_credit_cnt + pop_credit) == 'd0 |-> pop_valid == 'd0)
  if (!EnableAssertPushValidInReset) begin : gen_gated_push_valid_covers
    `BR_COVER(sender_reset_with_push_c, push_sender_in_reset && |push_valid)
    `BR_COVER(sender_reset_release_traffic_c,
              push_sender_in_reset && |push_valid ##1 !push_sender_in_reset ##[1:3] |fv_push_valid)
  end
  // ----------Data integrity Check----------
  jasper_scoreboard_3 #(
      .CHUNK_WIDTH(Width),
      .IN_CHUNKS(1),
      .OUT_CHUNKS(1),
      .SINGLE_CLOCK(1),
      .MAX_PENDING(MaxCredit)
  ) scoreboard (
      .clk(clk),
      .rstN(!rst),
      .incoming_vld(fv_push_valid[fv_flow]),
      .incoming_data(push_data[fv_flow]),
      .outgoing_vld(pop_valid[fv_flow]),
      .outgoing_data(pop_data[fv_flow])
  );

endmodule : br_credit_receiver_fpv_monitor

bind br_credit_receiver br_credit_receiver_fpv_monitor #(
    .NumFlows(NumFlows),
    .Width(Width),
    .MaxCredit(MaxCredit),
    .RegisterPushOutputs(RegisterPushOutputs),
    .PushCreditMaxChange(PushCreditMaxChange),
    .PopCreditMaxChange(PopCreditMaxChange),
    .EnableAssertFinalNotValid(EnableAssertFinalNotValid),
    .EnableAssertPushValidInReset(EnableAssertPushValidInReset)
) monitor (.*);
