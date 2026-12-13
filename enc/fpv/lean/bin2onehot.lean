-- SPDX-License-Identifier: Apache-2.0
import Rtl

-- The high input bit is in_valid. Ignore the index when it is clear.
-- A valid index must select one of the five implemented lanes.
theorem bin2onehot : ∀ x : Fin 16,
    x.val < 8 ∨ x.val % 8 < 5 →
    rtl[x] = if x.val < 8 then 0 else 2 ^ (x.val % 8) := by
  decide +kernel
