module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FilteredPullbackLeg
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

private abbrev squareVertex (i j : Fin 2) : Square.{u} _⦋0⦌ :=
  SSet.yonedaEquiv (squarePoint i j)

private theorem corner_eq_eval {X : SSet.{u}} (P : Square ⟶ X) (i j : Fin 2) :
    corner P i j = P.app (op ⦋0⦌) (squareVertex i j) :=
  by rw [corner, SSet.yonedaEquiv_comp]

private abbrev SpanShape : SSet.{u} := horn 2 (0 : Fin 3)

set_option backward.isDefEq.respectTransparency false in
private theorem normally_compact_source_at_cartesianStage
    {J A X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}}
    (d : simplicialRightCone J ⟶ (ihom A).obj X)
    (θ : A ⊗ simplicialRightCone J ⟶ (ihom I).obj X)
    (hCart : IsCartesianTransformation θ)
    (hTarget : θ ≫ arrowEndpoint X 1 = uncurry d)
    {α : A ⟶ (ihom I).obj X}
    (hTip : (A ◁ simplicialRightConePoint.app J) ≫ θ = fst A (Δ[0] : SSet.{u}) ≫ α)
    (k : J _⦋0⦌) (q : A _⦋0⦌)
    (hrel : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α q))
    (hsmall : IsKappaCompactObject.{u,v,w} τ
      ((atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ uncurry d).app (op ⦋0⦌) q)) :
    IsKappaCompactObject.{u,v,w} τ
      ((atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ θ ≫
        arrowEndpoint X 0).app (op ⦋0⦌) q) := by
  let β := atDiagramPoint q ≫ θ
  let S := atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ θ
  let R := squareOfArrowEdge (coneLeg k ≫ β)
  have hβ : IsCartesianTransformation β := fun e ↦ by
    rw [← Category.assoc]
    exact hCart (e ≫ atDiagramPoint q)
  have hR : IsPullbackSquare R := isPullbackSquare_squareOfArrowEdge hβ _
  have hRight : leftCylinderEndpoint 1 I ≫ R = arrowAt α q := by
    change leftCylinderEndpoint 1 I ≫ squareOfArrowEdge (coneLeg k ≫ β) = _
    rw [squareOfArrowEdge_rightConeLeg_right, diagramPoint_apex θ α hTip, arrowAt,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hLeft : leftCylinderEndpoint 0 I ≫ R = arrowAt S q := by
    change leftCylinderEndpoint 0 I ≫ squareOfArrowEdge (coneLeg k ≫ β) = _
    rw [squareOfArrowEdge_rightConeLeg_left, arrowAt, arrowAt]
    apply congrArg (arrowVertexEquiv X)
    change _ = (atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ θ).app
      (op ⦋0⦌) q
    rw [diagramPoint_atParameter θ q]
    rfl
  have hEnd (i : Fin 2) :
      (leftCylinderEndpoint 0 I ≫ R).app (op ⦋0⦌) (iv i) =
        (S ≫ arrowEndpoint X i).app (op ⦋0⦌) q := by
    rw [hLeft, arrowAt_endpoint]
  have hLower : (SSet.ι₁ ≫ R).app (op ⦋0⦌) (iv 0) =
      (atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ uncurry d).app (op ⦋0⦌) q := by
    rw [← (corner_eq_row R 0).2, (corner_eq_column R 1).1, hEnd 1]
    change ((atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ θ) ≫
      arrowEndpoint X 1).app (op ⦋0⦌) q = _
    rw [Category.assoc, hTarget]
  have hUpper : (SSet.ι₀ ≫ R).app (op ⦋0⦌) (iv 0) = (S ≫ arrowEndpoint X 0).app (op ⦋0⦌) q := by
    rw [← (corner_eq_row R 0).1, (corner_eq_column R 0).1, hEnd 0]
  exact hUpper ▸ hrel R hRight hR (hLower.symm ▸ hsmall)

/-- The exact coherent compact-pushout approximation remaining in the printed
reduction. The terminal corner is a colimit at the given diagram's actual
terminal vertex, and each supplying stage is an actual compact-valued
pushout square. -/
private def HasCompactPushoutApproximation {X : SSet.{u}} (τ : Cardinal.{v})
    (σ : Square ⟶ X) : Prop :=
  ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J)
    (d : simplicialRightCone J ⟶ (ihom Square).obj X),
    IsKappaFiltered J τ ∧ simplicialRightConePoint.app J ≫ d = functionSpaceDiagramPoint σ ∧
    IsColimitDiagram (d ≫ evalAtVertex (squareVertex 1 1) X) ∧
    ∀ k : J _⦋0⦌,
      let B := atParameter ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) k) ≫ uncurry d
      IsPushoutSquare B ∧ ∀ q : Square _⦋0⦌, IsKappaCompactObject.{u,v,w} τ (B.app (op ⦋0⦌) q)

set_option backward.isDefEq.respectTransparency false in
private theorem relativelyCompact_fourth_of_compactPushoutApproximation
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}}
    (hU : HasUniversalColimitsOfShape (SpanShape.{u}) X)
    (hColim : ∀ p : (SpanShape.{u}) ⟶ X, ∃ c, IsInfinityColimit p c)
    (hPushout : CompactPushoutClosed.{u,v,w} X τ)
    (hPullback : CompactPullbackClosed.{u,v,w} X τ)
    (α : Square ⟶ (ihom I).obj X) (hα : IsCartesianTransformation α)
    (h00 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 0)))
    (h10 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 1 0)))
    (h01 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 1)))
    (happrox : HasCompactPushoutApproximation.{u,v,w} τ (α ≫ arrowEndpoint X 1)) :
    IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 1 1)) := by
  obtain ⟨J, hSmall, d, hFilt, htip, hcolim, hstage⟩ := happrox
  let : FunctorToTypes.Small.{w} J := hSmall
  obtain ⟨θ, hθ, htarget, hApex⟩ := exists_cartesianConeLift hU.1 d α hα htip
  let q := squareVertex.{u} 1 1
  let β := atDiagramPoint q ≫ θ
  have hβ : IsCartesianTransformation β := fun e ↦ by
    rw [← Category.assoc]
    exact hθ (e ≫ atDiagramPoint q)
  have hβcol : IsColimitDiagram (β ≫ arrowEndpoint X 1) := by
    rw [diagramPoint_target d θ htarget]
    exact hcolim
  have hβApex : simplicialRightConePoint.app J ≫ β = SSet.const q ≫ α :=
    diagramPoint_apex θ α hApex q
  have hApproxRelative (k : J _⦋0⦌) : IsRelativelyKappaCompact.{u,v,w} τ
      (arrowAt (simplicialRightConeDiagram.app J ≫ β) k) := by
    let a := (simplicialRightConeDiagram.app J).app (op ⦋0⦌) k
    let σ := atParameter a ≫ θ
    have hσ := restrict_cartesianTransformation hθ a
    have hLower : IsPushoutSquare (σ ≫ arrowEndpoint X 1) := by
      change IsPushoutSquare ((atParameter a ≫ θ) ≫ arrowEndpoint X 1)
      rw [Category.assoc, htarget]
      exact (hstage k).1
    have hUpper : IsPushoutSquare (σ ≫ arrowEndpoint X 0) := by
      let r := horn20RightConeIsoSquare.hom ≫ σ
      have hr : IsCartesianTransformation r := fun e ↦ by
        rw [← Category.assoc]
        exact hσ (e ≫ horn20RightConeIsoSquare.hom)
      have hcR : IsColimitDiagram (r ≫ arrowEndpoint X 1) := by
        change IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ σ) ≫ arrowEndpoint X 1)
        rw [Category.assoc]
        exact hLower
      have hs := (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU r hr hcR
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ σ ≫ arrowEndpoint X 0)
      simpa only [r, Category.assoc] using hs
    have hSmall (i j : Fin 2) (hij : IsRelativelyKappaCompact.{u,v,w} τ
        (arrowAt α (squareVertex i j))) :
        IsKappaCompactObject.{u,v,w} τ (corner (σ ≫ arrowEndpoint X 0) i j) := by
      rw [corner_eq_eval]
      exact normally_compact_source_at_cartesianStage d θ hθ htarget hApex k
        (squareVertex i j) hij ((hstage k).2 _)
    have hSource : IsKappaCompactObject.{u,v,w} τ (corner (σ ≫ arrowEndpoint X 0) 1 1) :=
      hPushout _ hUpper (hSmall 0 0 h00) (hSmall 1 0 h10) (hSmall 0 1 h01)
    have hCodomain : IsKappaCompactObject.{u,v,w} τ ((σ ≫ arrowEndpoint X 1).app (op ⦋0⦌) q) := by
      change IsKappaCompactObject.{u,v,w} τ (((atParameter a ≫ θ) ≫ arrowEndpoint X 1).app (op ⦋0⦌) q)
      rw [Category.assoc, htarget]
      exact (hstage k).2 q
    have hf : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt σ q) := by
      apply relativelyCompact_of_compact_endpoints hPullback
      · rw [arrowAt_endpoint, ← corner_eq_eval]
        exact hSource
      · rw [arrowAt_endpoint]
        exact hCodomain
    have hEq : arrowAt σ q = arrowAt (simplicialRightConeDiagram.app J ≫ β) k := by
      apply congrArg (arrowVertexEquiv X)
      exact diagramPoint_atParameter θ q a
    exact hEq ▸ hf
  have hr := relativelyCompact_apex_of_cartesianColimitCone hFilt β hβ hβcol hApproxRelative
  rw [hβApex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hr
  exact hr

end
end HigherToposTheory.RelativeCompactCartesianPushout
