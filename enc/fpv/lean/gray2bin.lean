-- SPDX-License-Identifier: Apache-2.0
import Rtl

-- Re-encoding each decoded word must recover the original Gray input.
theorem gray2bin : ∀ g : Fin 32, (rtl[g] ^^^ (rtl[g] / 2)) = g.val := by
  decide +kernel
