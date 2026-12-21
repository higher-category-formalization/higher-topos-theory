module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

private theorem swap_column : leftCylinderEndpoint 1 I ≫ (β_ (I : SSet.{u}) I).hom = SSet.ι₁ := by
  rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]

private theorem swap_apex :
    IntervalCorrespondence.intervalEdge leafComparisonApex ≫ ((β_ (I : SSet.{u}) I).hom ▷ I) =
      IntervalCorrespondence.intervalEdge leafComparisonApex := by
  apply SSet.yonedaEquiv.injective
  rfl

/-- The other leaf change preserves the supplied original squares and also
produces an actual base-change square for the apex comparison. -/
theorem exists_swappedLeafPullbackComparison {X : SSet.{u}} [X.Quasicategory]
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (T : (Δ[2] : SSet.{u}) ⟶ X)
    (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hRow : SSet.ι₁ ≫ O = SSet.ι₁ ≫ R)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = leftCylinderEndpoint 1 I ≫ R)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = leftCylinderEndpoint 1 I ≫ O) :
    ∃ (F : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ X) (D : (I : SSet.{u}) ⊗ I ⟶ X),
      SSet.ι₀ ≫ F = O ∧ SSet.ι₁ ≫ F = R ∧
      (leftCylinderEndpoint 1 I ▷ I) ≫ F = leafComparisonLegClock ≫ T ∧
      (SSet.ι₁ ▷ I) ≫ F = fst I I ≫ SSet.ι₁ ≫ R ∧
      IsPullbackSquare D ∧ IntervalCorrespondence.intervalEdge leafComparisonApex ≫ F = SSet.ι₀ ≫ D ∧
      SSet.ι₁ ≫ D = stdSimplex.δ (2 : Fin 3) ≫ T := by
  let b := (β_ (I : SSet.{u}) I).hom
  obtain ⟨C, D, hC₀, hC₁, hMove, hFixed, hD, hAp, hUnit⟩ :=
    exists_leafPullbackComparison (b ≫ O) (b ≫ R) T ((isPullbackSquare_swap _).2 hO)
      ((isPullbackSquare_swap _).2 hR)
      (by simpa only [b, ← Category.assoc, swap_column] using hRow)
      (by simpa only [b, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint] using h₀)
      (by simpa only [b, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint] using h₁)
  refine ⟨(b ▷ I) ≫ C, D, ?_, ?_, ?_, ?_, hD, ?_, hUnit⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hC₀]
    simp only [b, SymmetricCategory.symmetry_assoc]
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hC₁]
    simp only [b, SymmetricCategory.symmetry_assoc]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc]
    change ((leftCylinderEndpoint 1 I ≫ (β_ (I : SSet.{u}) I).hom) ▷ I) ≫ C = _
    rw [swap_column, hMove]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc]
    change ((SSet.ι₁ ≫ (β_ (I : SSet.{u}) I).hom) ▷ I) ≫ C = _
    rw [ι₁_braiding_eq_leftCylinderEndpoint, hFixed]
    simp only [← Category.assoc, b, swap_column]
  · rw [← Category.assoc]
    change (_ ≫ ((β_ (I : SSet.{u}) I).hom ▷ I)) ≫ C = _
    rw [swap_apex, hAp]

end HigherToposTheory
