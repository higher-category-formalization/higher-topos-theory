module

import all Examples.OriginalHemisphereTargetPrismTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereTargetFinalTransport

/-!
# Moving `B(ℤ/2) → *` witness for coherent target finality invariance and equator-edge assembly

Instantiates `fatTarget_isHFinal_iff_of_transport` and
`exists_originalHemisphereBoundaryAssembly_of_equatorEdge` on the moving
`B(ℤ/2) → *` model (nonzero winding translation
`c ≫ productTranslationClass.hom ≠ c`): transporting `w_eq₀` to `w_eq₁` along
`(A_eq, B_eq)` preserves finality in `fatHemisphereTarget`, and supplying a
final target cone over the shifted equator vertex `d' = overcategoryVertex (Edge.id (overcategoryVertex e₁))`
discharges the full boundary comparison and lower marked restriction equality
through `tAbs` via `exists_originalHemisphereBoundaryAssembly_of_equatorEdge`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve KanAmbientComparison

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory
  quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local notation "e₁" => triangleEdgeInSlice ambientTriangle

set_option maxHeartbeats 2200000 in
private theorem degreeOne_equatorEdgeAssembly_of_prism
    (F : pullbackRightFunctor ambientFirst)
    (J' : nerve BG ⟶ boundarySlice e₁)
    (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
    (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereTargetInSlice e₁ 0)
    (hF : (pullbackInterval ambientFirst).IsAssociatedRight F)
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (hcl : HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
        HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
      HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0))
    (hfin : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)))
    (K_eq : HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) w_eq₁)
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct e₁ τ)
    (B : OriginalTriangleBoundary ambientTriangle τ P
      (SphereTruncation.ofFinalZero edgeFinal) (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (sphere : HomotopyCategory.mk
        (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation))) :
    let υ := SphereTruncation.ofFinalZero edgeFinal
    let d_id := overcategoryVertex (Edge.id (overcategoryVertex e₁))
    let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (equator : HomotopyCategory.mk (strictChartVertex J' ambientEquatorObject) ≅
        HomotopyCategory.mk d_id)
      (u : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
        pointRepresentable d_id)
      (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e₁ 0)
      (tAbs t : fatHemisphereTargetInSlice e₁ 0 ⟶ pointRepresentable d_id),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
        (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      nativeJoinedLeg e₁ 0 ≫ tAbs = evaluatedSphereToRepresentable e₁ 0 υ ∧
      thinToFatTargetInSlice e₁ 0 ≫ t = (targetRepresentableComparisonData e₁ 0 υ).val ∧
      projectedPointClass ambientProjection
          ((s ≫ fatHemisphereRestrictionInSlice e₁ 0) ≫ tAbs) =
        projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map ambientProjection) =
        projectedRepresentedClass ambientProjection M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0)
              (ambientBased F) J' hJ').symm) ≫
          η.hom ≫
          (mapHomotopyCategory (typedSlicePullback ambientFirst F)).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback ambientFirst F)) ≫
          HomotopyCategory.homMk B.boundary := by
  intro υ d_id γ
  obtain ⟨hterm⟩ := strictTerminal F hF
  have hd_proj : IsFinal _ (ambientProjection.app _ d_id) :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
      (triangleBoundaryProjection_trivialKanFibrations ambientTriangle) d_id).1
      (isFinal_overcategoryVertex_id _)
  obtain ⟨c_term⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hd_proj)).isTerminal_homotopyCategory
  obtain ⟨φ⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) J' hJ' υ (hterm.uniqueUpToIso c_term)
  obtain ⟨tAbs₀, htAbs₀, hAbs₀⟩ := exists_fatTargetEvaluation_onJoinedCone e₁ 0 υ
  let : (mapHomotopyCategory ambientProjection).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations ambientTriangle))
  obtain ⟨_, eqMap₀, T_d', heqCat₀, _, hTd', _⟩ :=
    exists_hemisphereConstantUpperMark e₁ 0 υ (𝟙 (pointRepresentable d_id))
      (categoricalEquivalences.id_mem _) (𝟙 (pointRepresentable d_id))
      (categoricalEquivalences.id_mem _)
  obtain ⟨_, hw_d'⟩ := constantUpperMark_isHFinal e₁ 0 υ (𝟙 (pointRepresentable d_id))
    (categoricalEquivalences.id_mem _) eqMap₀ heqCat₀ T_d' hTd'
  let w_d' : Over.mk (pointClass d_id) ⟶ fatHemisphereTargetInSlice e₁ 0 :=
    chartIdentity d_id ≫ T_d'
  obtain ⟨k₁', hk₁'⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk ((strictSliceEdge m_eq).map J') ≫ φ.hom)
  obtain ⟨r_k, hr_k⟩ := exists_representedEdge_eq k₁'
  obtain ⟨r_def, _, _, H_def, _⟩ := exists_nativeJoinedLeg_deformation e₁ 0
  have K_def : HemisphereChartPrism w_eq₁ ((w_eq₁ ≫ r_def) ≫ nativeJoinedLeg e₁ 0) := by
    simpa only [Category.comp_id, Category.assoc] using H_def.whisker w_eq₁ (𝟙 _)
  have hpr_eq : Nonempty (HemisphereChartPrism w_eq₁
      (chartIdentity (strictChartVertex J' sourceTest) ≫ r_k ≫ T_d')) :=
    (absoluteEquator_prism_iff ambientTriangle 0 υ w_eq₁
      (chartIdentity (strictChartVertex J' sourceTest) ≫ r_k ≫ T_d')
      (w_eq₁ ≫ r_def) K_def tAbs₀ htAbs₀ hAbs₀).2 (c_term.hom_ext _ _)
  obtain ⟨L_eq', hL_eq', hδ₁, hδ₀⟩ := (exists_markedTargetRestrictionEdge_iff e₁ 0 r_k
    w_eq₁ T_d').2 hpr_eq
  obtain ⟨hγ, equator, _, u, _, _, T, tAbs, t, _, _, _, _, _, _, _, huEq, htAbs, htNat, hLower,
    hUnit, _⟩ :=
    exists_originalHemisphereBoundaryAssembly_of_equatorEdge ambientTriangle (𝟙 BG) q 0 J'
      M s hfin υ B (ambientBased F) (ambientBased F) hJ' sphere m_eq hcl w_eq₁ K_eq
      d_id φ k₁' hk₁'.symm w_d' hw_d' L_eq'
      (hL_eq'.trans (congrArg (fun e ↦ SSet.yonedaEquiv.symm e.edge) hr_k)) hδ₁ hδ₀
  exact ⟨hγ, equator, u, T, tAbs, t, huEq, htAbs, htNat, hLower, hUnit⟩

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3200000 in
/-- On the moving `B(ℤ/2) → *` triangle, `fatTarget_isHFinal_iff_of_transport`
identifies finality across `(A_eq, B_eq)`, and
`exists_originalHemisphereBoundaryAssembly_of_equatorEdge` discharges the full
boundary comparison and lower marked restriction equality from the transported
`s`, `w_eq₁`, and a shifted equator target edge. -/
theorem degreeOne_targetFinalTransport_and_equatorEdgeAssembly :
    let υ := SphereTruncation.ofFinalZero edgeFinal
    let d_id := overcategoryVertex (Edge.id (overcategoryVertex e₁))
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    c ≫ productTranslationClass.hom ≠ c ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e₁)
      (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
      (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
        fatHemisphereTargetInSlice e₁ 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
        HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv
        (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) w_eq₁) ∧
      ∀ (hJ' : J' ≫ ambientProjection = ambientBased F)
        (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
        (P : BoundarySourceProduct e₁ τ)
        (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
        (sphere : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) (strictEvaluatedSphere q 0)) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation))),
        let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s
        ∃ (_hγ : IsIso γ)
          (equator : HomotopyCategory.mk (strictChartVertex J' ambientEquatorObject) ≅
            HomotopyCategory.mk d_id)
          (u : pointRepresentable (strictChartVertex J' ambientEquatorObject) ⟶
            pointRepresentable d_id)
          (T : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e₁ 0)
          (tAbs t : fatHemisphereTargetInSlice e₁ 0 ⟶ pointRepresentable d_id),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B
            (ambientBased F) (ambientBased F) J' hJ' sphere (asIso γ)
          HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
          nativeJoinedLeg e₁ 0 ≫ tAbs = evaluatedSphereToRepresentable e₁ 0 υ ∧
          thinToFatTargetInSlice e₁ 0 ≫ t = (targetRepresentableComparisonData e₁ 0 υ).val ∧
          projectedPointClass ambientProjection
              ((s ≫ fatHemisphereRestrictionInSlice e₁ 0) ≫ tAbs) =
            projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ tAbs) ∧
          projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T) ≫ t) ≫
              HomotopyCategory.homMk (υ.unit.map ambientProjection) =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0)
                  (ambientBased F) J' hJ').symm) ≫
              η.hom ≫
              (mapHomotopyCategory (typedSlicePullback ambientFirst F)).map sphere.hom ≫
              HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback ambientFirst F)) ≫
              HomotopyCategory.homMk B.boundary := by
  intro υ d_id c
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e₁ := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj,
      Category.comp_id]
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let : (modelObject R.Y).KanComplex := inferInstanceAs BG.KanComplex
  let : (modelObject R.Z).KanComplex := inferInstanceAs Pt.KanComplex
  let JR : nerve (modelObject R.X) ⟶ boundarySlice e₁ := J'
  have hJR : JR ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have h := R.exists_originalConstantUpperTargetPrism ambientTriangle 0 F Hc hHc JR hJR
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} (hpF : Fibration p') (hqF : Fibration q')
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      (letI := hpF; letI := hqF
      ∃ (m_eq : (strictHemisphereSource p' q' 0).val ⟶ (strictEvaluatedEquator p' 0).val)
        (s : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p' q' 0))) ⟶
          fatHemisphereSourceInSlice e₁ 0)
        (w_eq₁ : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p' q' 0))) ⟶
          fatHemisphereTargetInSlice e₁ 0),
        HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
            HomotopyCategory.homMk (strictTargetInclusionEdge p' q' 0) =
          HomotopyCategory.homMk (strictRestrictionEdge p' q' 0) ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          (jointEnd e₁ 0 (strictChartVertex J' (strictHemisphereSource p' q' 0)) s)) ∧
        Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) w_eq₁)) →
      ∃ (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
        (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
        (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
          fatHemisphereTargetInSlice e₁ 0),
        HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
            HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
          HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv
          (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)) ∧
        Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) w_eq₁) := by
    subst p' q'; intro hex; exact hex
  obtain ⟨m_eq0, _, w_eq₀, s0, w_eq₁0, _, _, _, A_eq, B_eq, _, hcl0, _, _, _, _, hfin0,
    hprism0, _, _, _, _, _, _, hBeq_j, _, _, hAeq₀, hBeq₀, hAeq₁, hBeq₁⟩ := h
  have _hiff := fatTarget_isHFinal_iff_of_transport e₁ 0
    (chartArrow (ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{0}) R.target))
      (strictSliceNerveEdge (boundaryChartMap (modelMap R.p) (modelMap R.q))))
    (w_eq₀.left ≫ fatTargetUnbased _ 0) (w_eq₁0.left ≫ fatTargetUnbased e₁ 0)
    A_eq B_eq hBeq_j hAeq₀ hBeq₀ hAeq₁ hBeq₁
  obtain ⟨m_eq, s, w_eq₁, hcl, hfin, ⟨K_eq⟩⟩ :=
    same R.pFibration R.qFibration modelMap_identity modelMap_terminal
      ⟨m_eq0, s0, w_eq₁0, hcl0, hfin0, hprism0⟩
  exact ⟨hmove, F, J', m_eq, s, w_eq₁, ⟨Hc, hHc⟩, hJ', hcl, hfin, ⟨K_eq⟩,
    fun hJ' τ P B M sphere => degreeOne_equatorEdgeAssembly_of_prism F J' m_eq s w_eq₁
      ⟨Hc, hHc⟩ hJ' hcl hfin K_eq τ P B M sphere⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
