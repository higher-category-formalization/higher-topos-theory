module

import HigherToposTheory.Chapter7.WielandPermutationClosure

/-!
# Order matters for the horizontal and diagonal permutations

The inverse permutation selects the input for each output slot.
Already the first slot distinguishes the two orders.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Exchange

example : (Exchange.a * t)⁻¹ 0 ≠ (t * Exchange.a)⁻¹ 0 := by decide

variable {X : Target} (x : Fin 4 → Elem X)

example : push (perm X (Exchange.a * t)) (quad x) =
    pair (pair (x 2) (x 0)) (pair (x 3) (x 1)) :=
  spec (Exchange.a * t) x

example : push (perm X (t * Exchange.a)) (quad x) =
    pair (pair (x 1) (x 3)) (pair (x 0) (x 2)) :=
  spec (t * Exchange.a) x

end HigherToposTheory.WielandTower.FourOp.Permutation
