module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FixedRankReassembly
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.InfinityColimitComparison

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "S" => SpanShape
local notation "Cone(" K ")" => simplicialJoin K P
local notation "baseι(" K ")" => simplicialJoinInl K P
local notation "apexι(" K ")" => simplicialJoinInr K P

set_option backward.isDefEq.respectTransparency false

private abbrev PointwiseCompact {X : SSet.{u}} (τ : Cardinal.{v}) (z : ((ihom S).obj X) _⦋0⦌) : Prop :=
  ∀ s : S _⦋0⦌, IsKappaCompactObject.{u,v,w} τ ((evalAtVertex s X).app (op ⦋0⦌) z)

/-- The only required generation input: a small original span colimit whose
vertices are pointwise compact at the prescribed rank. The old index need
not be filtered. -/
private def HasSmallCompactSpanPresentation {X : SSet.{u}} (τ : Cardinal.{v})
    (f : S ⟶ X) : Prop :=
  ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J) (d : Cone(J) ⟶ (ihom S).obj X),
    apexι(J) ≫ d = functionSpaceDiagramPoint f ∧ IsColimitDiagram d ∧
    ∀ j : J _⦋0⦌, PointwiseCompact.{u,v,w} τ ((baseι(J) ≫ d).app (op ⦋0⦌) j)

private theorem compactPushout_of_smallCompactSpanPresentation
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hX : PresheafAmbient.AdmitsSmallColimits.{w,u} X)
    (hClose : CompactSmallColimitsClosed.{u,v,w} X τ)
    (hPushout : CompactPushoutClosed.{u,v,w} X τ)
    (σ : Square.{u} ⟶ X) (hσ : IsPushoutSquare σ)
    (hSpan : HasSmallCompactSpanPresentation.{u,v,w} τ (baseι(S) ≫ horn20RightConeIsoSquare.hom ≫ σ)) :
    HasCompactPushoutApproximation.{u,v,w} τ σ := by
  obtain ⟨J, hJ, d, hTip, hd, hc⟩ := hSpan
  let : FunctorToTypes.Small.{w} J := hJ
  let FX : SSet.{u} := (ihom S).obj X
  let : FX.Quasicategory := functorSimplicialSet_quasicategory S X
  have hFX : PresheafAmbient.AdmitsSmallColimits.{w,u} FX := fun f ↦
    exists_colimitDiagram_functorSimplicialSet f (fun s ↦ hX (f ≫ evalAtVertex s X))
  have hFXClose {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
      (hK : LeanFormalizations.Quasicategories.IsKappaSmall K τ)
      (c : simplicialRightCone K ⟶ FX) (hc : IsColimitDiagram c)
      (hV : ∀ k : K _⦋0⦌, PointwiseCompact.{u,v,w} τ
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
      PointwiseCompact.{u,v,w} τ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
    intro s
    have hEval := (isColimitDiagram_functorSimplicialSet_iff c
      (fun s ↦ @hX K inferInstance ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s X))).1 hc s
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact hClose hK _ hEval (fun k ↦ by
      rw [← Category.assoc]
      exact hV k s)
  obtain ⟨K, hKsmall, e, hK, he, hApex, hStage⟩ :=
    exists_fixedRank_presentation hFX hτ (PointwiseCompact.{u,v,w} τ) @hFXClose d hd hc
  let : FunctorToTypes.Small.{w} K := hKsmall
  have hSmallSpan : FunctorToTypes.Small.{w} (SpanShape.{u}) := by
    intro n
    let : Finite ((Δ[2] : SSet.{u}).obj n) := inferInstance
    let : Finite ((SpanShape.{u}).obj n) := Finite.of_injective _ Subtype.val_injective
    exact small_of_injective (Finite.equivFin _).injective
  let : FunctorToTypes.Small.{w} (SpanShape.{u}) := hSmallSpan
  exact exists_compactPushoutApproximation_of_spanCone hK (fun b ↦ hX b) hPushout σ hσ e
    (hApex.trans hTip)
    ((isColimitDiagram_functorSimplicialSet_iff e
      (fun s ↦ @hX K hKsmall ((simplicialRightConeDiagram.app K ≫ e) ≫ evalAtVertex s X))).1 he)
    (fun k s ↦ by
      rw [← Category.assoc]
      exact hStage k s)

private theorem relativelyCompact_fourth_of_smallCompactSpanPresentation
    {X : SSet.{u}} [X.Quasicategory] {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hX : PresheafAmbient.AdmitsSmallColimits.{w,u} X)
    (hU : HasUniversalColimitsOfShape (SpanShape.{u}) X)
    (hClose : CompactSmallColimitsClosed.{u,v,w} X τ)
    (hPushout : CompactPushoutClosed.{u,v,w} X τ)
    (hPullback : CompactPullbackClosed.{u,v,w} X τ)
    (α : Square.{u} ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (hα : IsCartesianTransformation α)
    (hσ : IsPushoutSquare (α ≫ arrowEndpoint X 1))
    (h00 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 0)))
    (h10 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 1 0)))
    (h01 : IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 0 1)))
    (hSpan : HasSmallCompactSpanPresentation.{u,v,w} τ
      (baseι(S) ≫ horn20RightConeIsoSquare.hom ≫ α ≫ arrowEndpoint X 1)) :
    IsRelativelyKappaCompact.{u,v,w} τ (arrowAt α (squareVertex 1 1)) := by
  have hSmallSpan : FunctorToTypes.Small.{w} (SpanShape.{u}) := by
    intro n
    let : Finite ((Δ[2] : SSet.{u}).obj n) := inferInstance
    let : Finite ((SpanShape.{u}).obj n) := Finite.of_injective _ Subtype.val_injective
    exact small_of_injective (Finite.equivFin _).injective
  let : FunctorToTypes.Small.{w} (SpanShape.{u}) := hSmallSpan
  have hColim (f : SpanShape.{u} ⟶ X) : ∃ c, IsInfinityColimit f c := by
    obtain ⟨c, hb, hc⟩ := hX f
    exact ⟨(simplicialUndercategoryVertexEquiv f).symm ⟨c, hb⟩, by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc⟩
  exact relativelyCompact_fourth_of_compactPushoutApproximation hU hColim hPushout hPullback
    α hα h00 h10 h01 (compactPushout_of_smallCompactSpanPresentation hτ hX hClose hPushout
      (α ≫ arrowEndpoint X 1) hσ hSpan)

end
end HigherToposTheory.RelativeCompactCartesianPushout
