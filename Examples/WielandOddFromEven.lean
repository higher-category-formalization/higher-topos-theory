module

import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandEvenTests
import HigherToposTheory.Chapter7.WielandOddCoefficient

/-! The step from Sq² Sq⁴ to Sq³ Sq⁴ on the degree-seven class of the cyclic nerve. -/

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod WielandUnstableSquares

private def x : Mod2Cohomology B2 7 :=
  Quotient.mk (cocycleSetoid B2 7) (barCocycle2 7)

-- At j = 0 the old coefficient and the first-square multiplier are both odd.
private lemma leading : ((3 : ℕ).choose 3 : ZMod 2) = 1 :=
  (odd_coefficient (a := 2) (b := 4) (j := 0) even_two (by decide) (by decide)).trans
    (by decide)

-- The surviving term is the cyclic generator in degree fourteen.
example : ((3 : ℕ).choose 3 : ZMod 2) • (ordinarySquares B2).sq 7 7 x ≠ 0 := by
  rw [leading, one_smul]
  change Quotient.mk (cocycleSetoid B2 14) (barCocycle2 7 ≫ steenrodSq 7 7) ≠
    (0 : Mod2Cohomology B2 14)
  rw [barCocycle2_comp_steenrodSq, Nat.choose_self, Nat.cast_one, smulCocycle_one]
  exact barCocycle2_class_ne_zero 14

-- Only the even universal relation is assumed. The j = 1 coefficient vanishes.
example (h : UniversalAdem 2 4 7) :
    (ordinarySquares B2).sq 3 11 ((ordinarySquares B2).sq 4 7 x) =
      (ordinarySquares B2).sq 7 7 x := by
  have step := (universalAdem_iff 3 4 7).mp
    (universalAdem_odd_of_even (by decide) even_two (by decide) h) B2 x
  unfold SquareAction.AdemAt at step
  rw [Fin.sum_univ_two] at step
  change _ = ((3 : ℕ).choose 3 : ZMod 2) •
      (ordinarySquares B2).sq 7 7 ((ordinarySquares B2).sq 0 7 x) +
    ((2 : ℕ).choose 1 : ZMod 2) •
      (ordinarySquares B2).sq 6 8 ((ordinarySquares B2).sq 1 7 x) at step
  rwa [leading, one_smul, (ordinarySquares B2).sq_zero 7 x,
    show ((2 : ℕ).choose 1 : ZMod 2) = 0 by decide, zero_smul, add_zero] at step

end HigherToposTheory.WielandTower
