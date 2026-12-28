module

public import HigherToposTheory.Chapter7.WielandPointAdem
import HigherToposTheory.Chapter7.WielandSignedHalf

/-!
# The first-index universal Adem test

For the Sullivan argument in HTT Warning 7.2.2.31, this identifies the two
representatives to compare by a homotopy after computing the signed cup differential.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod WielandUnstableSquares

/-- Only the index zero contributes to the first-index test. Its coefficient is one
exactly when the right index is even. -/
theorem universalAdem_one_iff {b n : ℕ} (hb : 0 < b) :
    UniversalAdem 1 b n ↔
      Quotient.mk (cocycleSetoid (EM n) (n + b + 1))
        (𝟙 (EM n) ≫ steenrodSq b n ≫ steenrodSq 1 (n + b)) =
      Quotient.mk (cocycleSetoid (EM n) (n + b + 1))
        (if Even b then 𝟙 (EM n) ≫ steenrodSq (b + 1) n else emZero (n + b + 1)) := by
  unfold UniversalAdem SquareAction.AdemAt
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.mul_zero, firstAdem_coefficient hb,
    Nat.add_comm 1 b, ← Category.assoc]
  unfold SquareAction.composite
  rw [(ordinarySquares (EM n)).sq_zero n (emGenerator n)]
  split <;> simp only [one_smul, zero_smul] <;> rfl

end HigherToposTheory.WielandTower
