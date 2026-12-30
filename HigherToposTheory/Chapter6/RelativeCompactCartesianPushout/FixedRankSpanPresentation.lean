module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SmallDiagramPresentationOfReflector
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.AmbientProductRepresentableSlices
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FixedRankPresheafReflector
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactnessBridge
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutFromSmallSpan
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.ColimitConeFamilies
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import LeanFormalizations.Quasicategories.FilteredUniverse

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem isInitial_image_of_leftAdjoint
    {P X : SSet.{u}} [P.Quasicategory] [X.Quasicategory] {L : P ⟶ X} {G : X ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G) {p : P _⦋0⦌}
    (hp : LeanFormalizations.Quasicategories.IsInitial P p) :
    LeanFormalizations.Quasicategories.IsInitial X (L.app (op ⦋0⦌) p) := by
  let J := ⊥_ SSet.{u}
  let e := initialIsInitial (C := SSet.{u})
  let c := (simplicialJoinLeftUnitIso e (Δ[0] : SSet.{u})).inv ≫ SSet.const p
  have hTip : simplicialJoinInr J Δ[0] ≫ c = SSet.const p := by
    dsimp only [c]
    rw [← simplicialJoinLeftUnitIso_hom e, Iso.hom_inv_id_assoc]
  have hc : IsColimitDiagram c := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial e _).2
    rw [hTip, SSet.yonedaEquiv_const]
    exact hp
  have h := (isColimitDiagram_iff_isInitial_of_isInitial e (c ≫ L)).1
    (hAdj.isColimitDiagram_comp c hc)
  rwa [← Category.assoc, hTip, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h

private def spanLiftIso :
    indexLift.{u,w} SpanShape.{u} ≅ SpanShape.{max (u + 1) w} :=
  PresheafAmbient.ambientLift.{u,w}.mapIso (uliftHornIso.{u,u + 1} 2 0) ≪≫
    uliftHornIso.{u + 1,w} 2 0

private def spanOppositeNerveIso : (SpanShape.{u}).op ≅ nerve (SpanPoset.{u})ᵒᵈ :=
  SSet.opFunctor.mapIso horn20IsoNerveSpan ≪≫ nerveOrderDualIso SpanPoset.{u}

/-- The original span is a small colimit of pointwise compact spans, at the
fixed prescribed rank. Only the original accessibility rank is used to
obtain the reflector. -/
private theorem hasSmallCompactSpanPresentation_of_accessible
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] {κ τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    (hX : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,v,w} X κ)
    (f : SpanShape.{max (u + 1) w} ⟶ X) :
    HasSmallCompactSpanPresentation.{max (u + 1) w,v,u} τ f := by
  obtain ⟨A, hA, a, ha⟩ := hAcc
  let : A.Quasicategory := hA
  obtain ⟨L, G, hAdj, hG, hCont⟩ := exists_fixedRank_reflector hκ ha hX
  let P := PresheafAmbient.presheaves.{u,w} A
  let K := SpanShape.{u}
  let S := indexLift.{u,w} K
  let e := spanLiftIso.{u,w}
  have hP : PresheafAmbient.AdmitsSmallColimits.{u} P :=
    admitsSmallColimits_lift (B := printedPresheaves A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
  have hSmallCont : IsSmallKappaContinuous.{max (u+1) w,v,u} G κ :=
    ⟨⟨inferInstance, hκ, fun _ d ↦ hX d⟩, inferInstance, hCont⟩
  have hYoneda (a : (indexLift.{u,w} A) _⦋0⦌) :
      IsKappaCompactObject.{max (u+1) w,v,u} τ
        ((PresheafAmbient.yoneda.{u,w} A ≫ L).app (op ⦋0⦌) a) := by
    have hp : IsKappaCompactObject.{max (u+1) w,v,u} κ
        ((PresheafAmbient.yoneda.{u,w} A).app (op ⦋0⦌) a) :=
      (compactObject_iff_smallKappaCompact _).2
        ⟨⟨inferInstance, hκ, fun _ d ↦ hP d⟩, ambientYoneda_compact_at_rank a κ⟩
    exact compactObject_of_smallerRank hκτ hτ hX
      (IsQuasicategoryLeftAdjoint.isKappaCompactObject_image hAdj hSmallCont hp)
  have hGen (a : (indexLift.{u,w} (A ⊗ K.op)) _⦋0⦌) (s : S _⦋0⦌) :
      IsKappaCompactObject.{max (u+1) w,v,u} τ
        (((PresheafAmbient.yoneda.{u,w} (A ⊗ K.op)) ≫ (presheafProductOppositeIso A K).hom ≫
          evalAtVertex s P ≫ L).app (op ⦋0⦌) a) := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨s⟩⟩ := s
    rcases ambientEval_productRepresentable_initial_or_representable spanOppositeNerveIso s a
        with h | e
    · exact compactObject_of_initial hτ hX (isInitial_image_of_leftAdjoint hAdj h)
    · exact compactObject_of_homotopyIso ((mapHomotopyCategory L).mapIso e.some.symm) (hYoneda _)
  obtain ⟨J, hJsmall, d, hTip, hd, hStage⟩ := exists_smallDiagramPresentation_of_reflector A K hAdj hG
    hP hX (IsKappaCompactObject.{max (u+1) w,v,u} τ) (fun e h ↦ compactObject_of_homotopyIso e h)
    hGen (e.hom ≫ f)
  let q := d ≫ (preAppIso (C := X) e).hom
  refine ⟨J, hJsmall, q, ?_, ?_, ?_⟩
  · change simplicialRightConePoint.app J ≫ d ≫ (MonoidalClosed.pre e.inv).app X = _
    rw [← Category.assoc, hTip, functionSpaceDiagramPoint_pre, Iso.inv_hom_id_assoc]
  · exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (preAppIso (C := X) e).hom) d).2 hd
  · intro j s
    change IsKappaCompactObject.{max (u+1) w,v,u} τ
      ((simplicialJoinInl J Δ[0] ≫ (d ≫ (MonoidalClosed.pre e.inv).app X) ≫ evalAtVertex s X).app (op ⦋0⦌) j)
    rw [eval_pre]
    exact hStage j _

end
end HigherToposTheory.RelativeCompactCartesianPushout
