-- SPDX-License-Identifier: Apache-2.0
import Rtl

-- Bit 3 is out_valid and bits 2:0 carry the index. The input contract
-- admits zero and each single set bit, excluding multi-hot words.
theorem onehot2bin : rtl[0] = 0 ∧
    ∀ i : Fin 5, rtl.toList[2 ^ i.val]? = some (8 + i.val) := by
  decide +kernel
