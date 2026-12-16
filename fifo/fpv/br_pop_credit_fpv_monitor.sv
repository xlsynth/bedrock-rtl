// SPDX-License-Identifier: Apache-2.0

// Bedrock-RTL pop valid/credit FPV checks

`include "br_asserts.svh"
`include "br_registers.svh"

module br_pop_credit_fpv_monitor #(
    parameter int NumPopPorts = 1,
    parameter int MaxCredit = 1,
    parameter int PopCreditMaxChange = 1,
    parameter bit EnableCoverCreditWithhold = 1,
    localparam int CreditWidth = $clog2(MaxCredit + 1),
    localparam int PopCreditWidth = $clog2(PopCreditMaxChange + 1),
    localparam int CreditCalcWidth = $clog2(MaxCredit + PopCreditMaxChange + 1) + 1
) (
    input logic clk,
    input logic rst,

    // Pop-side reset interface.
    input logic pop_sender_in_reset,
    input logic pop_receiver_in_reset,

    // Pop-side credit/valid interface.
    input logic [PopCreditWidth-1:0] pop_credit,
    input logic [NumPopPorts-1:0] pop_valid,

    // An accepted read spends one credit, even when the response is delayed.
    input logic pop_issue,

    // Pop-side credits.
    input logic [CreditWidth-1:0] credit_initial_pop,
    input logic [CreditWidth-1:0] credit_withhold_pop,
    input logic [CreditWidth-1:0] credit_count_pop,
    input logic [CreditWidth-1:0] credit_available_pop
);
  logic fv_rst;
  logic [CreditWidth-1:0] fv_issue_credit_cnt;
  logic [CreditCalcWidth-1:0] fv_credit_before_debit;
  logic [CreditWidth-1:0] fv_credit_cnt;
  logic [CreditCalcWidth-1:0] fv_credit_cnt_next;
  logic [CreditWidth-1:0] fv_max_credit;
  logic fv_startup_grant;

  assign fv_rst = rst || pop_receiver_in_reset;
  // Count debits at issue. The receiver separately earns credit at delivery.
  assign fv_credit_before_debit = {1'b0, fv_issue_credit_cnt} + pop_credit;
  `BR_REGIX(fv_issue_credit_cnt, fv_credit_before_debit[CreditWidth-1:0] - pop_issue,
            credit_initial_pop, clk, fv_rst)
  assign fv_credit_cnt_next = fv_credit_cnt + pop_credit - $countones(pop_valid);
  `BR_REGIX(fv_credit_cnt, fv_credit_cnt_next[CreditWidth-1:0], credit_initial_pop, clk, fv_rst)
  assign fv_startup_grant = fv_issue_credit_cnt == '0 && pop_credit != '0 && !pop_issue;

  // ----------FV assumptions----------
  // Reset sets the sender's balance. The receiver owns the rest of the pool.
  `BR_ASSUME(pool_stable_a, $stable(fv_max_credit))
  `BR_ASSUME(pool_in_range_a, fv_max_credit > 0 && fv_max_credit <= MaxCredit)
  `BR_ASSUME(initial_credit_fits_a, $fell(fv_rst) |-> fv_issue_credit_cnt <= fv_max_credit)
  `BR_ASSUME(credit_initial_pop_a, credit_initial_pop <= MaxCredit)
  `BR_ASSUME(credit_withhold_pop_a, credit_withhold_pop <= MaxCredit)
  `BR_ASSUME(credit_withhold_liveness_a, s_eventually (credit_withhold_pop < fv_max_credit))
  `BR_ASSUME(legal_pop_credit_a, pop_credit <= PopCreditMaxChange)
  // A response for an earlier read can fund a return. The current read cannot
  // create room for that return in the pre-debit balance.
  `BR_ASSUME_CR(pop_credit_fits_a, pop_credit != '0 |-> fv_credit_before_debit <= fv_max_credit,
                clk, fv_rst)
  `BR_ASSUME(no_spurious_pop_credit_a,
             ({1'b0, fv_credit_cnt} + pop_credit) <= fv_max_credit + $countones(pop_valid))

  if (EnableCoverCreditWithhold) begin : gen_withhold
    `BR_COVER(credit_withhold_nonzero_a, credit_withhold_pop != '0)
  end else begin : gen_no_withhold
    `BR_ASSUME(credit_withhold_zero_a, credit_withhold_pop == '0)
  end

  // The first grant can be saved and then spent on a read without a second grant.
  `BR_COVER(zero_start_grant_c, $fell(fv_rst) && fv_startup_grant)
  `BR_COVER(zero_start_read_c, $fell(fv_rst) && fv_startup_grant ##1 pop_issue && pop_credit == '0)

  // ----------FV assertions----------
  `BR_ASSERT(credit_count_matches_issue_a, credit_count_pop == fv_issue_credit_cnt)
  `BR_ASSERT(fv_credit_sanity_a, fv_credit_cnt <= fv_max_credit)
  `BR_ASSERT(no_spurious_pop_valid_a, fv_credit_cnt == '0 && pop_credit == '0 |-> pop_valid == '0)

endmodule : br_pop_credit_fpv_monitor
