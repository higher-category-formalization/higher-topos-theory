module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualUnit
public import HigherToposTheory.Chapter5.AdjointColimitPreservation

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

/-- The actual unit restricted to a diagram, as a diagram in the arrow simplicial set. -/
@[expose] noncomputable def unitArrowDiagram {K X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : K ⟶ X) :
    K ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ (p ▷ (Δ[1] : SSet.{u})) ≫ η.h)

theorem unitArrowDiagram_zero {K X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : K ⟶ X) :
    unitArrowDiagram η p ≫ arrowEndpoint X 0 = p := by
  rw [unitArrowDiagram, curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]
  have he : (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ p ▷ (Δ[1] : SSet.{u}) =
      p ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
  rw [← Category.assoc, he, Category.assoc, η.h₀, Category.comp_id]

theorem unitArrowDiagram_one {K X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : K ⟶ X) :
    unitArrowDiagram η p ≫ arrowEndpoint X 1 = p ≫ L ≫ G := by
  rw [unitArrowDiagram, curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint,
    Category.assoc, SymmetricCategory.symmetry_assoc]
  have he : (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ p ▷ (Δ[1] : SSet.{u}) =
      p ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
  rw [← Category.assoc, he, Category.assoc, η.h₁]

end HigherToposTheory
