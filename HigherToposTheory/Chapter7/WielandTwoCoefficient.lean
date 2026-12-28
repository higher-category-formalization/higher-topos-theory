module

public import HigherToposTheory.Chapter7.WielandUniversalAdem

/-!
# The degree-two universal test for Sq² Sq²

For the Sullivan argument in HTT Warning 7.2.2.31, reduce the test to a
comparison of two maps from the degree-two cocycle space to the degree-six one.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod WielandUnstableSquares

/-- The two Adem coefficients are `choose 1 2 = 0` and `choose 0 0 = 1`,
so only the composite Sq³ Sq¹ survives on the right. -/
theorem universalAdem_two_iff :
    UniversalAdem 2 2 2 ↔
      Quotient.mk (cocycleSetoid (EM 2) 6)
        (𝟙 (EM 2) ≫ steenrodSq 2 2 ≫ steenrodSq 2 4) =
      Quotient.mk (cocycleSetoid (EM 2) 6)
        (𝟙 (EM 2) ≫ steenrodSq 1 2 ≫ steenrodSq 3 3) := by
  unfold UniversalAdem SquareAction.AdemAt
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceMul, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (show 1 < 2 by decide),
    Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, zero_add, ← Category.assoc]
  rfl

end HigherToposTheory.WielandTower
