-- SPDX-License-Identifier: Apache-2.0
import Rtl

-- Reflected order, including the one-bit transition from 31 back to 0.
theorem bin2gray : ∀ i : Fin 32,
    rtl[i] = (i.val ^^^ (i.val / 2)) ∧
    (let delta := rtl[i] ^^^ rtl[i + 1]
     delta ≠ 0 ∧ (delta &&& (delta - 1)) = 0) := by
  decide +kernel
