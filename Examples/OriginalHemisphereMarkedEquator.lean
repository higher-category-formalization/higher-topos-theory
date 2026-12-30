module

import all Examples.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedEquator

/-! The evaluated transport for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve KanAmbientComparison

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private instance : Fibration (𝟙 BG) :=
  (fibration_iff _).2 ((fibrations SSet.{0}).id_mem BG)

private theorem firstFinal : IsFinal _ (overcategoryVertex ambientFirst) :=
  (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) ambientFirst).1
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 ambientFirst_isIso))

private theorem identityPullbackIso (X : SSet.{0}) [Fibration (𝟙 X)] :
    Nonempty (HomotopyCategory.mk ((nervePullback (𝟙 X)).app _ (sliceVertex (fibrationObject (𝟙 X)))) ≅
      HomotopyCategory.mk (sliceVertex (fibrationObject (𝟙 X)))) := by
  let A := fibrationObject (𝟙 X)
  let a := sliceVertex A
  let B := (kanPullback (𝟙 X)).obj A
  have hv : (nervePullback (𝟙 X)).app _ a = sliceVertex B := by
    apply (coherentNerveVertexEquiv (lifted.{0,1} (KanSlice X))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    change (kanPullback (𝟙 X)).obj (a.obj _) = _
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  let m : B.val ⟶ A.val := Over.homMk B.val.hom (Category.comp_id _)
  have : IsIso m.left := by
    change IsIso (pullback.snd (𝟙 X) (𝟙 X))
    infer_instance
  have : IsIso (HomotopyCategory.homMk (strictSliceEdge m)) :=
    strictSliceEdge_isIso_of_weakEquivalence m
  rw [hv]
  exact ⟨asIso (HomotopyCategory.homMk (strictSliceEdge m))⟩

set_option maxHeartbeats 2600000 in
private theorem strictTerminal (F : pullbackRightFunctor ambientFirst)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F) :
    Nonempty (IsTerminal (HomotopyCategory.mk (strictChartVertex (ambientBased F) ambientEquatorObject))) := by
  let u := 𝟙 (ForgetEnrichment.of SSet.{1} ambientBG)
  let : Fibration (modelMap u) := (fibration_iff _).2
    (modelMap_identity.symm ▸ (fibrations SSet.{0}).id_mem BG)
  have h := ambientSliceChart_mate u F hF
  rw [show modelMap u = 𝟙 BG from modelMap_identity] at h
  have he : (ambientSliceChart ambientBG).app _ (sliceVertex ambientFirstObject) =
      overcategoryVertex ambientFirst := by
    have h' := ambientSliceChart_fibrationVertex u
    have same {p : BG ⟶ BG} [Fibration p] (hp : p = 𝟙 BG) :
        fibrationObject p = ambientFirstObject := by subst p; rfl
    rw [same modelMap_identity] at h'
    exact h'
  let a := sliceVertex ambientFirstObject
  obtain ⟨β⟩ := identityPullbackIso BG
  obtain ⟨η⟩ := arrow_iso_of_areHomotopic h (Edge.id a)
  let γ : HomotopyCategory.mk ((nervePullback (𝟙 BG) ≫ ambientSliceChart ambientBG).app _ a) ≅
      HomotopyCategory.mk ((ambientBased F).app _ a) := Arrow.leftFunc.mapIso η
  let term := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 firstFinal)).isTerminal_homotopyCategory.some
  exact ⟨term.ofIso (eqToIso (congrArg HomotopyCategory.mk he.symm) ≪≫
    ((mapHomotopyCategory (ambientSliceChart ambientBG)).mapIso β).symm ≪≫ γ ≪≫
    ((mapHomotopyCategory (ambientBased F)).mapIso strictEquatorIso).symm)⟩

private theorem evaluationFinal {C : SSet.{1}} [C.Quasicategory] {x : C _⦋0⦌}
    (hx : IsFinal C x) (τ : SphereTruncation x 0) :
    IsFinal _ (overcategoryVertex τ.evaluation) := by
  have ha : τ.apex = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ τ.cone) := by
    have h := τ.evaluation.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero τ.apex)
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ sphereEvaluationEdge.{1} 0 = simplicialJoinInl _ _ := by
      unfold sphereEvaluationEdge
      erw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInl_naturality, Category.id_comp]
    rw [τ.evaluation_eq, ← Category.assoc, hδ] at h
    rw [h, SSet.yonedaEquiv_const]
  have ht : IsTruncatedObject (-2) τ.apex := by
    rw [ha]
    apply τ.isLimit.isTruncatedObject
    intro v
    rw [τ.cone_restrict]
    have h0 : (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (Opposite.op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    change IsTruncatedObject (-2) (C.map (⦋0⦌.const ⦋0⦌ 0).op x)
    rw [h0, CategoryTheory.Functor.map_id]
    exact (isTruncatedObject_neg_two_iff_isFinal _).2 hx
  let term := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory.some
  let fin := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hx)).isTerminal_homotopyCategory.some
  have he : IsIso (HomotopyCategory.homMk τ.evaluation) := by
    rw [fin.hom_ext (HomotopyCategory.homMk τ.evaluation) (term.uniqueUpToIso fin).hom]
    infer_instance
  exact (isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) τ.evaluation).1
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 he))

private theorem edgeFinal : IsFinal _ (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) := by
  apply (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
    (sphereSliceProjection_trivialKanFibrations ambientSecond) _).2
  rw [sphereSliceProjection_triangleVertex]
  exact firstFinal

private theorem projectedTerminal
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0) :
    Nonempty (IsTerminal (HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation)))) := by
  have h := (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle) _).1 (evaluationFinal edgeFinal υ)
  exact ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 h)).isTerminal_homotopyCategory

local notation "e₁" => triangleEdgeInSlice ambientTriangle

private def readsStrictMark
    (J : nerve BG ⟶ boundarySlice e₁)
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J)
    (s : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
    (v : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ nativeTargetCones e₁ 0)
    (υ : SphereTruncation (overcategoryVertex e₁) 0) : Prop :=
  letI := projectedInclusion_isIso ambientTriangle (𝟙 BG) q 0 J M
  let w := s ≫ fatHemisphereRestrictionInSlice e₁ 0
  ∃ (n : pointRepresentable (strictChartVertex J ambientEquatorObject) ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
    (t : fatHemisphereTargetInSlice e₁ 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (T : pointRepresentable (strictChartVertex J ambientTargetObject) ⟶ fatHemisphereTargetInSlice e₁ 0),
    let b := chartIdentity (strictChartVertex J sourceTest) ≫ M.restriction ≫ T
    categoricalEquivalences n.left ∧ categoricalEquivalences t.left ∧
    nativeJoinedLeg e₁ 0 ≫ t = evaluatedSphereToRepresentable e₁ 0 υ ∧
    Nonempty (HemisphereChartPrism w b) ∧
    projectedPointClass ambientProjection (w ≫ t) =
      projectedPointClass ambientProjection (v ≫ evaluatedSphereToRepresentable e₁ 0 υ) ∧
    projectedPointClass ambientProjection (v ≫ evaluatedSphereToRepresentable e₁ 0 υ) =
      projectedPointClass ambientProjection (b ≫ t) ∧
    projectedPointClass ambientProjection (b ≫ t) =
      projectedRepresentedClass ambientProjection M.restriction ≫
        inv (projectedRepresentedClass ambientProjection M.inclusion) ≫
          projectedRepresentedClass ambientProjection n

set_option maxHeartbeats 1700000 in
private theorem readMark (F : pullbackRightFunctor ambientFirst)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F)
    (J : nerve BG ⟶ boundarySlice e₁) (hJ : J ≫ ambientProjection = ambientBased F)
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J)
    (s : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
    (v : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ nativeTargetCones e₁ 0)
    (K : HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) (v ≫ nativeJoinedLeg e₁ 0))
    (υ : SphereTruncation (overcategoryVertex e₁) 0) : readsStrictMark J M s v υ := by
  obtain ⟨d⟩ := strictTerminal F hF
  obtain ⟨c⟩ := projectedTerminal υ
  obtain ⟨k⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0 (ambientBased F) J hJ υ
    (d.uniqueUpToIso c)
  obtain ⟨n, hn, _⟩ := exists_representedEquivalence_of_iso k
  obtain ⟨t, ht, ht'⟩ := exists_fatTargetEvaluation_onJoinedCone e₁ 0 υ
  obtain ⟨_, T, _, hT, _⟩ := exists_strictMarkedEquator ambientTriangle (𝟙 BG) q 0 J M υ n hn t ht
  let b := chartIdentity (strictChartVertex J sourceTest) ≫ M.restriction ≫ T
  have hb : projectedPointClass ambientProjection (v ≫ evaluatedSphereToRepresentable e₁ 0 υ) =
      projectedPointClass ambientProjection (b ≫ t) := c.hom_ext _ _
  refine ⟨n, t, T, hn, ht', ht,
    (absoluteEquator_prism_iff ambientTriangle 0 υ _ b v K t ht ht').2 hb, ?_, hb, hT⟩
  simpa only [Category.id_comp, Category.assoc, ht] using
    (K.whisker (𝟙 _) t).projectedPointClass_eq ambientProjection

set_option maxHeartbeats 3200000 in
/-- The nonzero winding translation changes the source comparison. On the
same lift used for Cartesian transport, the literal lower and upper
restrictions end at a point joined to the independent strict mark. -/
theorem degreeOne_markedEquator :
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    let P := (Δ[0] : SSet.{1})
    let L := (Δ[1] : SSet.{1})
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J : nerve BG ⟶ boundarySlice e₁)
      (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J)
      (s : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
      (v : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ nativeTargetCones e₁ 0)
      (H : fatJoin P (Lower 0 ⊗ L) ⊗ coherentIso.{1} ⟶ D)
      (G : fatJoin P (Sphere 0) ⊗ coherentIso.{1} ⟶ D),
      let w := s ≫ fatHemisphereRestrictionInSlice e₁ 0
      let eq := w.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetEquator e₁ 0
      let up := w.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetUpper e₁ 0
      let A := (fatJoin.map (𝟙 P) (equatorLower 0 ▷ L) ▷ coherentIso.{1}) ≫ H
      let B := (fatJoin.map (𝟙 P) (upperSphere 0) ▷ coherentIso.{1}) ≫ G
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J ≫ ambientProjection = ambientBased F ∧
      c ≫ productTranslationClass.hom ≠ c ∧
      (fatJoin.map (𝟙 P) (equatorUpper 0) ▷ coherentIso.{1}) ≫ B =
        (fatJoin.map (𝟙 P) (SSet.ι₁ : Equator 0 ⟶ Equator 0 ⊗ L) ▷ coherentIso.{1}) ≫ A ∧
      transportEnd _ coherentIso.x₁ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e₁ (Equator 0)) _ eq).val ∧
      transportEnd _ coherentIso.x₁ ≫ B = (fatOvercategoryHomEquiv _ _ up).val ∧
      eq = (s.left ≫ fatSourceUnbased e₁ 0 ≫ fatSourceLower e₁ 0) ≫ fatCylinderRestrict e₁ (equatorLower 0) ∧
      up = (s.left ≫ fatSourceUnbased e₁ 0 ≫ fatSourceSphere e₁ 0) ≫ sphereUp 0 ∧
      Nonempty (HemisphereChartPrism w (v ≫ nativeJoinedLeg e₁ 0)) ∧
      ∀ υ, readsStrictMark J M s v υ := by
  intro c D P L
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J : nerve BG ⟶ boundarySlice e₁ := ambientBased F ≫ j
  have hJ : J ≫ ambientProjection = ambientBased F := by
    rw [show J = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj, Category.comp_id]
  obtain ⟨M, _⟩ := exists_originalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 (ambientBased F) J hJ
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let JR : nerve (modelObject R.X) ⟶ boundarySlice e₁ := J
  have hJR : JR ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J (strictHemisphereSource p' q' 0) = strictChartVertex J sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex JR (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J sourceTest := same modelMap_identity modelMap_terminal
  have h := R.exists_originalAbsoluteEquatorCylinder ambientTriangle 0 F Hc hHc JR hJR
  dsimp only at h
  rw [ha] at h
  obtain ⟨_, _, _, _, H, G, s, v, _, _, _, _, _, _, _, hjoint, _, _, _, _, _, hA, hB,
    heq, hup, ⟨K⟩, _⟩ := h
  exact ⟨F, J, M, s, v, H, G, ⟨Hc, hHc⟩, hJ, hmove, hjoint, hA, hB, heq, hup, ⟨K⟩,
    readMark F ⟨Hc, hHc⟩ J hJ M s v K⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
