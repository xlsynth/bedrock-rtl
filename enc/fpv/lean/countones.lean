-- SPDX-License-Identifier: Apache-2.0
import Rtl

-- Count the positions set in the six-bit input independently of the adder.
theorem countones : ∀ x : Fin 64,
    rtl[x] = ((List.range 6).filter fun i => x.val.testBit i).length := by
  decide +kernel
