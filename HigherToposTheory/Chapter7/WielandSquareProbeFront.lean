module

public import HigherToposTheory.Chapter7.WielandSquareProbePaths
public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Alexander–Whitney faces of the six (2,2)-shuffles

For the product test in HTT Warning 7.2.2.31, only XXYY and YYXX survive
normalization, one for each order of the factors.
-/

public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.SquareProbe

open SimplicialSteenrod

/-- Only XXYY starts with two steps in the left coordinate. -/
theorem front (i : Fin 6) :
    (frontFace 2 2 ≫ L i = 𝟙 _ ∧ backFace 2 2 ≫ R i = 𝟙 _ ∧ i = 0) ∨
      (¬ Function.Injective (frontFace 2 2 ≫ L i).toOrderHom ∧ i ≠ 0) := by
  revert i
  decide

/-- Exchanging coordinates singles out YYXX for the opposite product. -/
theorem back (i : Fin 6) :
    (frontFace 2 2 ≫ R i = 𝟙 _ ∧ backFace 2 2 ≫ L i = 𝟙 _ ∧ i = 5) ∨
      (¬ Function.Injective (frontFace 2 2 ≫ R i).toOrderHom ∧ i ≠ 5) := by
  revert i
  decide

end HigherToposTheory.WielandTower.SquareProbe
