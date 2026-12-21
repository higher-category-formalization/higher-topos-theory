module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackInversion
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal

public section

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

private theorem leftEdge_left_outer :
    leftCylinderEndpoint 0 I ≫ leftSquareInclusion.{u} =
      leftCylinderEndpoint 0 I ≫ outerSquareInclusion := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem rightEdge_right_outer :
    leftCylinderEndpoint 1 I ≫ rightSquareInclusion.{u} =
      leftCylinderEndpoint 1 I ≫ outerSquareInclusion := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem bottomEdge_left :
    SSet.ι₁ ≫ leftSquareInclusion.{u} = stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- If the lower outer square is the original center-leg triangle with a
degenerate left column, its inverted right column inverts the apex edge of
the upper band. -/
theorem inverted_apex_of_centerBands {X Y : SSet.{u}} [Y.Quasicategory]
    {L : X ⟶ Y} (hS : IsPullbackStableArrowClass (invertedArrows L))
    (U V : (J : SSet.{u}) ⊗ I ⟶ X) (B : (I : SSet.{u}) ⊗ I ⟶ X)
    (hw : SSet.ι₁ ≫ U = SSet.ι₀ ≫ V)
    (hU : IsPullbackSquare (leftSquareInclusion ≫ U))
    (hV : IsPullbackSquare (rightSquareInclusion ≫ V))
    (hVB : outerSquareInclusion ≫ V = B)
    (hVT : SSet.ι₁ ≫ V = stdSimplex.σ (0 : Fin 2) ≫ SSet.ι₁ ≫ B)
    (hCenter : leftCylinderEndpoint 1 I ≫ B ∈ invertedArrows L)
    (hFixed : leftCylinderEndpoint 0 I ≫ B ∈ invertedArrows L) :
    SSet.ι₀ ≫ leftSquareInclusion ≫ U ∈ invertedArrows L := by
  apply inverted_top_of_pullbackGrid hS U V hw hU hV
  · rwa [← Category.assoc, rightEdge_right_outer, Category.assoc, hVB]
  · rw [← Category.assoc, bottomEdge_left, Category.assoc, hVT, ← Category.assoc,
      stdSimplex_δ_two_comp_σ_zero, Category.assoc, stdSimplex.δ_one_eq_const]
    simp only [← Category.assoc, SSet.comp_const, SSet.const_comp]
    exact inverted_const L _
  · rwa [← Category.assoc, leftEdge_left_outer, Category.assoc, hVB]

end HigherToposTheory
