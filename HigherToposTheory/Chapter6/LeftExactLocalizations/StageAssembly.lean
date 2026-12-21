module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ConeComparisonComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
public import HigherToposTheory.Chapter6.LeftExactLocalizations.PullbackComparisonFactors
public import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitComparisonDescent
public import HigherToposTheory.Chapter3.CartesianExponentials

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

/-- Exchange the diagram and interval coordinates of a comparison. -/
noncomputable def transposeComparison {A X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj X) : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u}) A).hom ≫ uncurry F)

private theorem transposeComparison_at {A X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj X) (a : A _⦋0⦌) :
    comparisonArrowAt (transposeComparison F) a = F ≫ evalAtVertex a X := by
  rw [comparisonArrowAt, transposeComparison, uncurry_curry, SymmetricCategory.symmetry_assoc,
    comp_evalAtVertex]

private theorem transposeComparison_pre {A B X : SSet.{u}} (i : A ⟶ B)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj X) :
    i ≫ transposeComparison F = transposeComparison (F ≫ (pre i).app X) := by
  apply uncurry_injective
  rw [transposeComparison, transposeComparison, uncurry_natural_left, uncurry_curry, uncurry_curry,
    uncurry_pre_app]
  simp only [← Category.assoc, BraidedCategory.braiding_naturality_right]

/-- The diagram restriction of a comparison over the long stage is the
actual unit viewed as a diagram of arrows. -/
theorem transposeComparison_restrict_unit {A X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (i : (Λ[2, 2] : SSet.{u}) ⟶ A)
    (η : AdjunctionUnitTransformation L G) (p : (Λ[2, 2] : SSet.{u}) ⟶ X)
    (W : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj X)
    (hW : W ≫ (pre i).app X = cospanStageLongEdge ≫ curry (localizationCospanStages η p)) :
    i ≫ transposeComparison W = unitArrowDiagram η p := by
  rw [transposeComparison_pre, hW, transposeComparison, uncurry_natural_left, uncurry_curry,
    localizationCospanStages_long, unitArrowDiagram]

end HigherToposTheory
