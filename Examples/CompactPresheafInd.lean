module

import HigherToposTheory.Chapter5.CompactPresheafInd
import HigherToposTheory.Chapter5.IndUniversalProperty
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import HigherToposTheory.Chapter5.SmallPosetNerve
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-! The original density diagram of the colimit of the walking Yoneda arrow
contains both ends of that arrow in one finite stage.

HTT Proposition 5.3.5.10 supplies a continuous extension of the compact
inclusion, and HTT Proposition 5.3.5.12 makes it an equivalence. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheoryExamples.CompactPresheafInd

open DiagramDecomposition PointwiseKanExtension

noncomputable section

private abbrev A : SSet.{0} := nerve (Fin 2)
private abbrev B : SSet.{1} := (SSet.uliftFunctor.{1,0}).obj A
private abbrev J := printedYonedaEmbedding A
private abbrev P := printedPresheaves A
private abbrev κ := Cardinal.aleph0.{2}
private abbrev a₀ : B _⦋0⦌ := ULift.up (nerveEquiv.symm 0)
private abbrev a₁ : B _⦋0⦌ := ULift.up (nerveEquiv.symm 1)

set_option backward.isDefEq.respectTransparency false in
private theorem yoneda_endpoints_ne : J.app (op ⦋0⦌) a₀ ≠ J.app (op ⦋0⦌) a₁ := by
  intro h
  let : B.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let F := SSet.mapHomotopyCategory J
  obtain ⟨hF⟩ := (printedYonedaEmbedding_isFullyFaithful A).ordinary
  let m : F.obj (HomotopyCategory.mk a₁) ⟶ F.obj (HomotopyCategory.mk a₀) :=
    eqToHom (congrArg HomotopyCategory.mk h.symm)
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (hF.preimage m)
  let f := e.edge.down
  have hsrc : f.obj 0 = (1 : Fin 2) := congrArg (fun z : B _⦋0⦌ ↦ z.down.obj 0) e.src_eq
  have htgt : f.obj 1 = (0 : Fin 2) := congrArg (fun z : B _⦋0⦌ ↦ z.down.obj 0) e.tgt_eq
  have hn := leOfHom (f.map' 0 1)
  change f.obj (0 : Fin 2) ≤ f.obj (1 : Fin 2) at hn
  rw [hsrc, htgt] at hn
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hn

set_option backward.isDefEq.respectTransparency false in
private theorem finite_walking_arrow : IsKappaSmall B κ := by
  apply (isKappaSmall_ulift_iff A κ).2
  exact (hasCardinalLT_nonDegenerate_posetNerve_iff (le_refl κ)).2
    (hasCardinalLT_of_finite _ _ (le_refl κ))

set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (X : P _⦋0⦌), let K := printedYonedaDensityIndex A X
      let G := smallSimplicialSubsetDiagram K κ
      let N := nerve (SmallSimplicialSubsets K κ)
      ∃ (Q : simplicialRightCone (decompositionSSet G) ⟶ P)
        (d : N ⟶ (printedCompactPresheaves A κ).toSSet)
        (S : SmallSimplicialSubsets K κ)
        (a : B ⟶ S.val.toSSet),
        let c := simplicialRightConeFunctor.map (nerveInclusion G) ≫ Q
        let q := coneMap G S ≫ simplicialRightConeDiagram.app _ ≫ Q
        let b := a ≫ simplicialRightConeDiagram.app _ ≫ q
        simplicialRightConeFunctor.map (prefixInclusion G) ≫ Q = printedYonedaDensityCone A X ∧
        simplicialRightConePoint.app N ≫ c = SSet.const X ∧
        d ≫ (printedCompactPresheaves A κ).ι = simplicialRightConeDiagram.app N ≫ c ∧
        IsColimitDiagram c ∧ IsColimitDiagram q ∧
        simplicialRightConeDiagram.app S.val.toSSet ≫ q = S.val.ι ≫ printedYonedaDensityDiagram A X ∧
        b = J ∧ b.app (op ⦋0⦌) a₀ ≠ b.app (op ⦋0⦌) a₁ := by
  let : FunctorToTypes.Small.{0} B := fun _ ↦ inferInstanceAs (Small.{0} (ULift.{1} _))
  obtain ⟨p, hp, _⟩ := exists_colimitDiagram_functorSpaces J
  let X : P _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app B ≫ p)
  let X₀ : (Δ[0] : SSet.{1}) ⟶ P := SSet.const X
  have hX : simplicialRightConePoint.app B ≫ p = X₀ :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const X).symm
  let K := printedYonedaDensityIndex A X
  let π := simplicialOvercategoryProjection X₀
  let g := (simplicialOvercategoryHomEquiv X₀ B).symm ⟨p, hX⟩
  have hg : g ≫ π = (𝟙 B) ≫ J := by
    rw [simplicialOvercategoryProjection_homEquiv, Category.id_comp]
    change simplicialRightConeDiagram.app B ≫
      ((simplicialOvercategoryHomEquiv X₀ B) g).val = J
    rw [Equiv.apply_symm_apply]
    exact hp
  let a : B ⟶ K := pullback.lift g (𝟙 B) hg
  let S : SmallSimplicialSubsets K κ :=
    ⟨Subcomplex.range a, LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi
      (Subcomplex.toRange a) finite_walking_arrow⟩
  obtain ⟨Q, d, _, _, hQ, hc, hcX, hd, hs⟩ :=
    exists_printedCompactPresheaf_presentation A X Cardinal.isRegular_aleph0
  obtain ⟨hq, hqbase, _⟩ := hs S
  let q := coneMap (smallSimplicialSubsetDiagram K κ) S ≫ simplicialRightConeDiagram.app _ ≫ Q
  have h : Subcomplex.toRange a ≫ (simplicialRightConeDiagram.app S.val.toSSet ≫ q) = J := by
    rw [show simplicialRightConeDiagram.app S.val.toSSet ≫ q =
      S.val.ι ≫ printedYonedaDensityDiagram A X from hqbase, ← Category.assoc]
    change (Subcomplex.toRange a ≫ (Subcomplex.range a).ι) ≫ printedYonedaDensityDiagram A X = J
    rw [Subcomplex.toRange_ι]
    change a ≫ (pullback.snd π J ≫ J) = J
    rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
  exact ⟨X, Q, d, S, Subcomplex.toRange a, hQ, hcX, hd, hc, hq, hqbase, h,
    h.symm ▸ yoneda_endpoints_ne⟩

open MonoidalClosed in
/-- Apply `printedPresheafInd` to the continuous extension of the compact inclusion
given by HTT Proposition 5.3.5.10. -/
example :
    ∃ (D : SSet.{0}) (_ : D.Quasicategory)
      (i : (SSet.uliftFunctor.{1,0}).obj D
        ⟶ (printedCompactPresheaves A Cardinal.aleph0.{0}).toSSet)
      (F : (indObjects D Cardinal.aleph0.{0}).toSSet ⟶ P),
      SimplicialMap.IsCategoricalEquivalence i ∧
      PreservesSmallKappaFilteredColimits.{1,0,0} F Cardinal.aleph0.{0} ∧
      SSet.functionSpaceIsoClass (printedIndYoneda D Cardinal.isRegular_aleph0 ≫ F) =
        SSet.functionSpaceIsoClass (i ≫ (printedCompactPresheaves A Cardinal.aleph0.{0}).ι) ∧
      SimplicialMap.IsCategoricalEquivalence F := by
  obtain ⟨D, hD, i, hi, hAll⟩ := printedPresheafInd A Cardinal.isRegular_aleph0.{0}
  let : D.Quasicategory := hD
  let E := (SSet.uliftFunctor.{1,0}).obj D
  let : E.Quasicategory := (quasicategory_ulift_iff D).2 hD
  let f : E ⟶ P := i ≫ (printedCompactPresheaves A Cardinal.aleph0.{0}).ι
  let r := IndUniversalProperty.yonedaRestriction D Cardinal.isRegular_aleph0.{0} P
  have hr : SSet.categoricalEquivalences r :=
    IndUniversalProperty.categoricalEquivalences_yonedaRestriction
      (A := D) (D := P) Cardinal.isRegular_aleph0
      (hasSmallKappaFilteredColimits_printedPresheaves A Cardinal.aleph0.{0})
  have : (IndUniversalProperty.continuousFunctors D Cardinal.aleph0.{0} P :
      SSet.{1}).Quasicategory := by
    unfold IndUniversalProperty.continuousFunctors
    infer_instance
  have := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hr
  let y := (SSet.mapHomotopyCategory r).objPreimage
    (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv E P f))
  let e := (SSet.mapHomotopyCategory r).objObjPreimageIso
    (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv E P f))
  let x := HomotopyCategory.objEquiv y
  let F := (SSet.functionSpaceVertexEquiv (indObjects D Cardinal.aleph0.{0}).toSSet P).symm x.val
  have hF : PreservesSmallKappaFilteredColimits.{1,0,0} F Cardinal.aleph0.{0} :=
    (IndUniversalProperty.mem_continuousFunctors_obj_zero D _ P x.val).1 x.property
  have hx : r.app (op ⦋0⦌) x =
      SSet.functionSpaceVertexEquiv E P (printedIndYoneda D Cardinal.isRegular_aleph0 ≫ F) := by
    dsimp only [r]
    rw [IndUniversalProperty.yonedaRestriction_eq, NatTrans.comp_app_apply]
    change ((pre (printedIndYoneda D Cardinal.isRegular_aleph0)).app P).app (op ⦋0⦌) x.val = _
    rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  have h : SSet.functionSpaceIsoClass (printedIndYoneda D Cardinal.isRegular_aleph0 ≫ F) =
      SSet.functionSpaceIsoClass f :=
    Quotient.sound ⟨eqToIso (congrArg HomotopyCategory.mk hx.symm) ≪≫ e⟩
  exact ⟨D, hD, i, F, hi, hF, h, hAll F hF h⟩

end

end HigherToposTheoryExamples.CompactPresheafInd
