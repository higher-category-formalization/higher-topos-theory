module

import HigherToposTheory.Chapter7.WielandExchangeBase

/-!
# Order matters for the horizontal and diagonal permutations

The inverse permutation selects the input for each output slot.
Already the first slot distinguishes the two orders.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Exchange

example : (Exchange.a * t)⁻¹ 0 ≠ (t * Exchange.a)⁻¹ 0 := by decide

end HigherToposTheory.WielandTower.FourOp.Permutation
