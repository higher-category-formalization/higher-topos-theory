module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

private abbrev Square : SSet.{u} := I ⊗ I

private abbrev iv (i : Fin 2) : (I : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private abbrev squarePoint (i j : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Square :=
  lift (SSet.const (iv i)) (SSet.const (iv j))

private abbrev corner {X : SSet.{u}} (P : Square ⟶ X) (i j : Fin 2) : X _⦋0⦌ :=
  SSet.yonedaEquiv (squarePoint i j ≫ P)

private theorem corner_eq_row {X : SSet.{u}} (P : Square ⟶ X) (i : Fin 2) :
    corner P i 0 = (SSet.ι₀ ≫ P).app (op ⦋0⦌) (iv i) ∧
    corner P i 1 = (SSet.ι₁ ≫ P).app (op ⦋0⦌) (iv i) := by
  have h₀ : squarePoint.{u} i 0 = (SSet.const (iv i) : Δ[0] ⟶ I) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
  have h₁ : squarePoint.{u} i 1 = (SSet.const (iv i) : Δ[0] ⟶ I) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
  constructor
  · rw [corner, h₀, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · rw [corner, h₁, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem corner_eq_column {X : SSet.{u}} (P : Square ⟶ X) (j : Fin 2) :
    corner P 0 j = (leftCylinderEndpoint 0 I ≫ P).app (op ⦋0⦌) (iv j) ∧
    corner P 1 j = (leftCylinderEndpoint 1 I ≫ P).app (op ⦋0⦌) (iv j) := by
  have h₀ : squarePoint.{u} 0 j = (SSet.const (iv j) : Δ[0] ⟶ I) ≫ leftCylinderEndpoint 0 I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  have h₁ : squarePoint.{u} 1 j = (SSet.const (iv j) : Δ[0] ⟶ I) ≫ leftCylinderEndpoint 1 I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  constructor
  · rw [corner, h₀, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  · rw [corner, h₁, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private abbrev arrowAt {Q X : SSet.{u}} (α : Q ⟶ (ihom I).obj X) (x : Q _⦋0⦌) : I ⟶ X :=
  arrowVertexEquiv X (α.app (op ⦋0⦌) x)

private theorem arrowAt_endpoint {Q X : SSet.{u}} (α : Q ⟶ (ihom I).obj X)
    (x : Q _⦋0⦌) (i : Fin 2) :
    (arrowAt α x).app (op ⦋0⦌) (iv i) = (α ≫ arrowEndpoint X i).app (op ⦋0⦌) x := by
  have h := arrowEndpoint_of_point ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ Q) ≫ α) i
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  have he := congrArg SSet.yonedaEquiv h
  rw [Category.assoc, SSet.yonedaEquiv_comp,  SSet.yonedaEquiv_const, edgeEndpointPoint, SSet.yonedaEquiv_const] at he
  exact he.symm

/-- The closure hypothesis expressed on the three actual base vertices of a
pullback square. -/
private def CompactPullbackClosed (X : SSet.{u}) (τ : Cardinal.{v}) : Prop :=
  ∀ (P : Square ⟶ X), IsPullbackSquare P →
    IsKappaCompactObject.{u,v,w} τ (corner P 1 0) →
    IsKappaCompactObject.{u,v,w} τ (corner P 0 1) →
    IsKappaCompactObject.{u,v,w} τ (corner P 1 1) →
    IsKappaCompactObject.{u,v,w} τ (corner P 0 0)

/-- The compact-colimit theorem applied to the original walking span. -/
private def CompactPushoutClosed (X : SSet.{u}) (τ : Cardinal.{v}) : Prop :=
  ∀ (P : Square ⟶ X), IsPushoutSquare P →
    IsKappaCompactObject.{u,v,w} τ (corner P 0 0) →
    IsKappaCompactObject.{u,v,w} τ (corner P 1 0) →
    IsKappaCompactObject.{u,v,w} τ (corner P 0 1) →
    IsKappaCompactObject.{u,v,w} τ (corner P 1 1)

private theorem relativelyCompact_of_compact_endpoints {X : SSet.{u}}
    {τ : Cardinal.{v}} (hP : CompactPullbackClosed.{u,v,w} X τ) (f : I ⟶ X)
    (hSource : IsKappaCompactObject.{u,v,w} τ (f.app (op ⦋0⦌) (iv 0)))
    (hTarget : IsKappaCompactObject.{u,v,w} τ (f.app (op ⦋0⦌) (iv 1))) :
    IsRelativelyKappaCompact.{u,v,w} τ f := by
  intro R hr hup hz
  have h₁ := (corner_eq_column R 0).2
  have h₂ := (corner_eq_column R 1).2
  rw [hr] at h₁ h₂
  have h₃ := (corner_eq_row R 0).2
  have h₄ := (corner_eq_row R 0).1
  exact h₄ ▸ hP R hup (h₁.symm ▸ hSource) (h₃.symm ▸ hz) (h₂.symm ▸ hTarget)

private theorem source_compact_of_relativelyCompact {X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) {τ : Cardinal.{v}} {f : I ⟶ X}
    (hrel : IsRelativelyKappaCompact.{u,v,w} τ f)
    (hTarget : IsKappaCompactObject.{u,v,w} τ (f.app (op ⦋0⦌) (iv 1))) :
    IsKappaCompactObject.{u,v,w} τ (f.app (op ⦋0⦌) (iv 0)) := by
  let D := snd (I : SSet.{u}) I ≫ f
  have hRight : leftCylinderEndpoint 1 I ≫ D = f := by simp [D, leftCylinderEndpoint]
  let q := functionSpaceVertexEquiv I X f
  have hConst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (I : SSet.{u}) ⟶ Δ[0]) ≫
      functionSpaceDiagramPoint f = SSet.const q := by
    rw [SSet.const_comp]
    congr 1
  have hArrow : horizontalArrowDiagram D = SSet.const q := by
    apply uncurry_injective
    rw [HigherToposTheory.horizontalArrowDiagram, uncurry_curry, ← hConst, uncurry_functionSpaceDiagramPoint]
    simp [D]
  have hD : IsPullbackSquare D := (isCartesianEdge_horizontalArrowDiagram_iff D).1
    (hArrow.symm ▸ hp.isCartesianEdge_const q)
  have h₀ : (SSet.ι₀ ≫ D).app (op ⦋0⦌) (iv 0) = f.app (op ⦋0⦌) (iv 0) := by
    dsimp only [D]
    rw [← Category.assoc]
    rfl
  have h₁ : (SSet.ι₁ ≫ D).app (op ⦋0⦌) (iv 0) = f.app (op ⦋0⦌) (iv 1) := by
    dsimp only [D]
    rw [← Category.assoc]
    rfl
  exact h₀ ▸ hrel D hRight hD (h₁.symm ▸ hTarget)

end
end HigherToposTheory.RelativeCompactCartesianPushout
