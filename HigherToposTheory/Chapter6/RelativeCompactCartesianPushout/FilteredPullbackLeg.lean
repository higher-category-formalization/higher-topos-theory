module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

private def squareOfArrowEdge {X : SSet.{u}} (l : I ⟶ (ihom I).obj X) : I ⊗ I ⟶ X :=
  (β_ I I).hom ≫ uncurry l

private theorem horizontalArrowDiagram_squareOfArrowEdge {X : SSet.{u}} (l : I ⟶ (ihom I).obj X) :
    horizontalArrowDiagram (squareOfArrowEdge l) = l := by
  rw [HigherToposTheory.horizontalArrowDiagram, squareOfArrowEdge,
    SymmetricCategory.symmetry_assoc, curry_uncurry]

private theorem squareOfArrowEdge_left {X : SSet.{u}} (l : I ⟶ (ihom I).obj X) :
    leftCylinderEndpoint 0 I ≫ squareOfArrowEdge l =
      arrowVertexEquiv X (l.app (op ⦋0⦌) (iv 0)) := by
  rw [squareOfArrowEdge, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
    SymmetricCategory.symmetry_assoc]
  have h := arrowClassEdge_eq l (1 : Fin 2)
  rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
  exact h.symm

private theorem squareOfArrowEdge_right {X : SSet.{u}} (l : I ⟶ (ihom I).obj X) :
    leftCylinderEndpoint 1 I ≫ squareOfArrowEdge l =
      arrowVertexEquiv X (l.app (op ⦋0⦌) (iv 1)) := by
  rw [squareOfArrowEdge, ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
    SymmetricCategory.symmetry_assoc]
  have h := arrowClassEdge_eq l (0 : Fin 2)
  rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
  exact h.symm

private theorem squareOfArrowEdge_bottom {X : SSet.{u}} (l : I ⟶ (ihom I).obj X) :
    SSet.ι₁ ≫ squareOfArrowEdge l = l ≫ arrowEndpoint X 1 := by
  rw [← horizontalArrowDiagram_endpoint_one, horizontalArrowDiagram_squareOfArrowEdge]

private abbrev coneLeg {J : SSet.{u}} (k : J _⦋0⦌) : I ⟶ simplicialRightCone J :=
  rightConeLeg k

private theorem rightConeLeg_start {J : SSet.{u}} (k : J _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLeg k = SSet.const k ≫ simplicialRightConeDiagram.app J := by
  change stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      SSet.const k ≫ simplicialJoinInl J (Δ[0] : SSet.{u})
  rw [← Category.assoc]
  have he : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1
    ext i
    fin_cases i
    rfl
  rw [he, simplicialJoinInl_naturality]

private theorem rightConeLeg_finish {J : SSet.{u}} (k : J _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLeg k = simplicialRightConePoint.app J := by
  change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinInr J (Δ[0] : SSet.{u})
  rw [← Category.assoc]
  have he : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
    change stdSimplex.map _ = stdSimplex.map _
    congr 1
    ext i
    fin_cases i
    rfl
  rw [he, simplicialJoinInr_naturality, Category.id_comp]

private theorem squareOfArrowEdge_rightConeLeg_left {J X : SSet.{u}}
    (β : simplicialRightCone J ⟶ (ihom I).obj X) (k : J _⦋0⦌) :
    leftCylinderEndpoint 0 I ≫ squareOfArrowEdge (coneLeg k ≫ β) =
      arrowAt (simplicialRightConeDiagram.app J ≫ β) k := by
  rw [squareOfArrowEdge_left]
  apply congrArg (arrowVertexEquiv X)
  calc
    _ = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (coneLeg k ≫ β)) := by
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    _ = _ := by rw [← Category.assoc, rightConeLeg_start, Category.assoc,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem squareOfArrowEdge_rightConeLeg_right {J X : SSet.{u}}
    (β : simplicialRightCone J ⟶ (ihom I).obj X) (k : J _⦋0⦌) :
    leftCylinderEndpoint 1 I ≫ squareOfArrowEdge (coneLeg k ≫ β) =
      arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ β)) := by
  rw [squareOfArrowEdge_right]
  apply congrArg (arrowVertexEquiv X)
  calc
    _ = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (coneLeg k ≫ β)) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    _ = _ := by rw [← Category.assoc, rightConeLeg_finish]

private theorem isPullbackSquare_squareOfArrowEdge {X : SSet.{u}} [X.Quasicategory]
    {J : SSet.{u}} {β : J ⟶ (ihom I).obj X} (hβ : IsCartesianTransformation β) (e : I ⟶ J) :
    IsPullbackSquare (squareOfArrowEdge (e ≫ β)) := by
  rw [← isCartesianEdge_horizontalArrowDiagram_iff, horizontalArrowDiagram_squareOfArrowEdge]
  exact (isCartesianTransformation_iff_cartesianEdges β).1 hβ e

private theorem relativelyCompact_apex_of_cartesianColimitCone
    {J X : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} J] {τ : Cardinal.{v}}
    (hJ : IsKappaFiltered J τ) (β : simplicialRightCone J ⟶ (ihom I).obj X)
    (hβ : IsCartesianTransformation β) (hc : IsColimitDiagram (β ≫ arrowEndpoint X 1))
    (hk : ∀ k, IsRelativelyKappaCompact.{u,v,w} τ
      (arrowAt (simplicialRightConeDiagram.app J ≫ β) k)) :
    IsRelativelyKappaCompact.{u,v,w} τ
      (arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ β))) := by
  let f := arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ β))
  have tip : stdSimplex.δ (0 : Fin 2) ≫ f =
      simplicialRightConePoint.app J ≫ β ≫ arrowEndpoint X 1 := by
    rw [← edgeEndpointPoint_one, ← arrowEndpoint_of_point, Category.assoc]
  let R (k : J _⦋0⦌) := squareOfArrowEdge (coneLeg k ≫ β)
  refine isRelativelyKappaCompact_of_filteredConePullbacks hJ (β ≫ arrowEndpoint X 1) hc f tip R
    (fun k ↦ isPullbackSquare_squareOfArrowEdge hβ _) (squareOfArrowEdge_rightConeLeg_right β)
    (fun k ↦ ?_) (fun k ↦ squareOfArrowEdge_rightConeLeg_left β k ▸ hk k)
  dsimp only [R]
  rw [squareOfArrowEdge_bottom, Category.assoc]
  rfl

end
end HigherToposTheory.RelativeCompactCartesianPushout
