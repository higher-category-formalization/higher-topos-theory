module

public import HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.TestMapPullback
import HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.TestMapPullback
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

set_option backward.isDefEq.respectTransparency false in
/-- The compact-source variant of the printed reduction of HTT Lemma 6.1.6.6: with a compact
pushout approximation of the target square and a compact terminal target, the terminal source is
compact. No pullback stability of compact objects is used. -/
private theorem compactSource_fourth_of_compactPushoutApproximation
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}}
    (hU : HasUniversalColimitsOfShape (SpanShape.{u}) X)
    (hColim : ∀ p : (SpanShape.{u}) ⟶ X, ∃ c, IsInfinityColimit p c)
    (hPushout : CompactPushoutClosed.{u,v,w} X τ)
    (α : Square ⟶ (ihom I).obj X) (hα : IsCartesianTransformation α)
    (h00 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 0)))
    (h10 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 1 0)))
    (h01 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 1)))
    (hTip : IsKappaCompactObject.{u,v,w} τ ((α ≫ arrowEndpoint X 1).app (op ⦋0⦌) (squareVertex 1 1)))
    (happrox : HasCompactPushoutApproximation.{u,v,w} τ (α ≫ arrowEndpoint X 1)) :
    IsKappaCompactObject.{u,v,w} τ ((α ≫ arrowEndpoint X 0).app (op ⦋0⦌) (squareVertex 1 1)) := by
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
  have hApproxSource (k : J _⦋0⦌) : IsKappaCompactObject.{u,v,w} τ
      ((simplicialRightConeDiagram.app J ≫ β ≫ arrowEndpoint X 0).app (op ⦋0⦌) k) := by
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
    rw [corner_eq_eval] at hSource
    change IsKappaCompactObject.{u,v,w} τ
      ((arrowEndpoint X 0).app (op ⦋0⦌) ((atParameter a ≫ θ).app (op ⦋0⦌) q)) at hSource
    rw [diagramPoint_atParameter θ q a] at hSource
    exact hSource
  have hT : IsKappaCompactObject.{u,v,w} τ ((β ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app J))) := by
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hβApex, Category.assoc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    exact hTip
  have h := isKappaCompactObject_apexSource_of_cartesianColimitCone hFilt β hβ hβcol hT
    hApproxSource
  rwa [← SSet.yonedaEquiv_comp, ← Category.assoc, hβApex, Category.assoc, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const] at h

end
end HigherToposTheory.RelativeCompactCartesianPushout
