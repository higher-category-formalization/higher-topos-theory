module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.PrismVertexCoordinates
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.PullbackComparisonFactors
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

private theorem squareTriangle_zero_first :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 = leftCylinderEndpoint 0 I := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem squareTriangle_zero_last :
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 0 = SSet.ι₁ := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem squareTriangle_one_first :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 = SSet.ι₀ := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem squareTriangle_one_last :
    stdSimplex.δ (0 : Fin 3) ≫ squareTriangle.{u} 1 = leftCylinderEndpoint 1 I := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- In a commutative square with inverted vertical edges and inverted bottom
edge, the top edge is inverted. The two square triangles identify the actual
top edge with the composite through the other three edges. -/
theorem inverted_top_of_square {X Y : SSet.{u}} [Y.Quasicategory] (L : X ⟶ Y)
    (P : (I : SSet.{u}) ⊗ I ⟶ X)
    (hBottom : SSet.ι₁ ≫ P ∈ invertedArrows L)
    (hLeft : leftCylinderEndpoint 0 I ≫ P ∈ invertedArrows L)
    (hRight : leftCylinderEndpoint 1 I ≫ P ∈ invertedArrows L) :
    SSet.ι₀ ≫ P ∈ invertedArrows L := by
  have hDiag := inverted_long_of_triangle L (squareTriangle 0 ≫ P)
    (by simpa only [← Category.assoc, squareTriangle_zero_first] using hLeft)
    (by simpa only [← Category.assoc, squareTriangle_zero_last] using hBottom)
  have hTop := inverted_first_of_triangle L (squareTriangle 1 ≫ P)
    (by simpa only [← Category.assoc, squareTriangle_one_last] using hRight)
    (by simpa only [← Category.assoc, triangle_diagonal] using hDiag)
  simpa only [← Category.assoc, squareTriangle_one_first] using hTop

private theorem sharedPrismColumn : leftCylinderEndpoint 1 I ≫ leftSquareInclusion.{u} =
    leftCylinderEndpoint 0 I ≫ rightSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [leftSquareInclusion, rightSquareInclusion, tensorHom_id, Category.assoc,
      whiskerRight_fst, leftCylinderEndpoint, lift_fst_assoc]
    exact (const_middleVertex_eq I).symm
  · simp [leftSquareInclusion, rightSquareInclusion, leftCylinderEndpoint]

private theorem topRow_leftFace : SSet.ι₀ ≫ leftSquareInclusion.{u} =
    stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftSquareInclusion, SSet.ι₀]
private theorem bottomRow_leftFace : SSet.ι₁ ≫ leftSquareInclusion.{u} =
    stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftSquareInclusion, SSet.ι₁]

/-- The center comparison is inverted if the lower left square has
degenerate left and bottom edges and the lower right square pulls back an
inverted center edge. The upper left square pulls back its actual section. -/
theorem inverted_top_of_pullbackGrid {X Y : SSet.{u}} [Y.Quasicategory]
    {L : X ⟶ Y} (hS : IsPullbackStableArrowClass (invertedArrows L))
    (U V : (J : SSet.{u}) ⊗ I ⟶ X) (hw : SSet.ι₁ ≫ U = SSet.ι₀ ≫ V)
    (hU : IsPullbackSquare (leftSquareInclusion ≫ U))
    (hV : IsPullbackSquare (rightSquareInclusion ≫ V))
    (hCenter : leftCylinderEndpoint 1 I ≫ rightSquareInclusion ≫ V ∈ invertedArrows L)
    (hBottom : SSet.ι₁ ≫ leftSquareInclusion ≫ V ∈ invertedArrows L)
    (hLeft : leftCylinderEndpoint 0 I ≫ leftSquareInclusion ≫ V ∈ invertedArrows L) :
    SSet.ι₀ ≫ leftSquareInclusion ≫ U ∈ invertedArrows L := by
  have hs := (isPullbackStable_invertedArrows_iff L).1 hS
  have swap₀ : SSet.ι₀ ≫ (β_ (I : SSet.{u}) I).hom = leftCylinderEndpoint 0 I :=
    LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint I
  have swap₁ : SSet.ι₁ ≫ (β_ (I : SSet.{u}) I).hom = leftCylinderEndpoint 1 I :=
    LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint I
  have hVLeft' := hs ((β_ (I : SSet.{u}) I).hom ≫ rightSquareInclusion ≫ V)
    ((isPullbackSquare_swap _).2 hV)
    (by simpa only [← Category.assoc, swap₁] using hCenter)
  have hVLeft : leftCylinderEndpoint 0 I ≫ rightSquareInclusion ≫ V ∈ invertedArrows L := by
    simpa only [← Category.assoc, swap₀] using hVLeft'
  have hRight : leftCylinderEndpoint 1 I ≫ leftSquareInclusion ≫ V ∈ invertedArrows L := by
    rw [← Category.assoc, sharedPrismColumn, Category.assoc]
    exact hVLeft
  have hSection := inverted_top_of_square L (leftSquareInclusion ≫ V) hBottom hLeft hRight
  have hEq : SSet.ι₁ ≫ leftSquareInclusion ≫ U = SSet.ι₀ ≫ leftSquareInclusion ≫ V := by
    rw [← Category.assoc, bottomRow_leftFace, Category.assoc, hw, ← Category.assoc, ← topRow_leftFace, Category.assoc]
  have hBottomU : SSet.ι₁ ≫ leftSquareInclusion ≫ U ∈ invertedArrows L := by
    rw [hEq]
    exact hSection
  exact hs (leftSquareInclusion ≫ U) hU hBottomU

end HigherToposTheory
