module
import HigherToposTheory.Chapter7.WielandPointAction
import HigherToposTheory.Chapter7.CyclicNerveSquares

/-! In the Adem relation for Sq⁴ Sq³ only the term at j = 2 survives. -/

open scoped Simplicial
namespace HigherToposTheory.WielandTower
open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod WielandUnstableSquares

private theorem four_three {M : SquareAction} (h : M.Adem) (n : ℕ) (u : M.grade n) :
    M.sq 4 (n + 3) (M.sq 3 n u) = M.sq 5 (n + 2) (M.sq 2 n u) := by
  have e := h 4 3 (by decide) n u
  rw [Fin.sum_univ_three] at e
  simpa [Nat.choose, SquareAction.composite] using e

example (ordinarySquares_adem : ∀ X : SSet.{0}, (ordinarySquares X).Adem)
    (X : SSet.{0}) (n : ℕ) (u : Mod2Cohomology X n) :
    (ordinarySquares X).sq 4 (n + 3) ((ordinarySquares X).sq 3 n u) =
      (ordinarySquares X).sq 5 (n + 2) ((ordinarySquares X).sq 2 n u) :=
  four_three (ordinarySquares_adem X) n u

example (pointedSquares_adem : ∀ {X : SSet.{0}} (x : X _⦋0⦌), (pointedSquares x).Adem)
    {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ) (u : PointH x n) :
    (pointedSquares x).sq 4 (n + 3) ((pointedSquares x).sq 3 n u) =
      (pointedSquares x).sq 5 (n + 2) ((pointedSquares x).sq 2 n u) :=
  four_three (pointedSquares_adem x) n u

-- On the cyclic nerve the two squares multiply by choose 3 3 and choose 6 4.
example : ∃ u : PointH b2 3,
    mod2CohomologyB2Equiv 10 (forgetPoint b2 10
      ((pointedSquares b2).sq 4 6 ((pointedSquares b2).sq 3 3 u))) = 1 := by
  let u : PointH b2 3 :=
    (SSet.RelativeMorphism.ofSimplex₀ (barCocycle2 3) b2 (zeroVertex (ZMod 2) 3) rfl).homotopyClass
  refine ⟨u, ?_⟩
  change mod2CohomologyB2Equiv (3 + 3 + 4)
    (forgetPoint b2 (3 + 3 + 4) (pointSq b2 4 (3 + 3) (pointSq b2 3 3 u))) = 1
  rw [forgetPoint_sq, forgetPoint_sq, mod2CohomologySq_B2, mod2CohomologySq_B2,
    show ((3 + 3 : ℕ).choose 4 : ZMod 2) = 1 by decide, Nat.choose_self, Nat.cast_one,
    one_mul, one_mul]
  exact mod2CohomologyB2Equiv_barCocycle2 3

end HigherToposTheory.WielandTower
