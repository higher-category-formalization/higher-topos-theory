module

public import HigherToposTheory.Chapter7.WielandAdemAt

/-!
# The right side of the Adem relation

For HTT Warning 7.2.2.31 we use the same sum on a square action and on its
product with the tuple action, before establishing the relation itself.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The sum in `SquareAction.AdemAt` on a homogeneous class. -/
@[expose] public noncomputable def ademRight (M : SquareAction) (a b n : ℕ)
    (x : M.grade n) : M.grade (n + b + a) :=
  ∑ j : Fin (a / 2 + 1),
    ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
      M.composite (a + b - j.val) j.val n (n + b + a) (by omega) x

end HigherToposTheory.WielandTower
