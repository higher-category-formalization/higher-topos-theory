module

import all Examples.OriginalHemisphereStrictTargetHomotopy
import all HigherToposTheory.Chapter6.OriginalHemisphereTargetPrismTransport

/-!
# Moving `B(ℤ/2) → *` witness for target prism transport across the retained cylinder

Instantiates `CommonKanTriangle.exists_originalConstantUpperTargetPrism` on
`ambientCommonTriangle` in the moving `B(ℤ/2) → *` model (nonzero winding
translation `c ≫ productTranslationClass.hom ≠ c`), producing a joint-final
transported source `s` whose literal restriction `s ≫ fatHemisphereRestrictionInSlice`
is joined by an explicit `HemisphereChartPrism` over `a` to the transported
constant-upper strict target probe `w_eq₁`.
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

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3200000 in
/-- On the moving `B(ℤ/2) → *` triangle, the single retained Cartesian cylinder
produces a joint-final transported source `s` and a transported constant-upper
target probe `w_eq₁` joined to `s ≫ fatHemisphereRestrictionInSlice e₁ 0` by an
explicit `HemisphereChartPrism` over `strictChartVertex J' sourceTest`. -/
theorem degreeOne_constantUpperTargetPrism :
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e₁)
      (m_eq : sourceTest.val ⟶ ambientEquatorObject.val)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
      (w_eq₁ : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
        fatHemisphereTargetInSlice e₁ 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      c ≫ productTranslationClass.hom ≠ c ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0) =
        HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv
        (jointEnd e₁ 0 (strictChartVertex J' sourceTest) s)) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e₁ 0) w_eq₁) := by
  intro c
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
    subst p' q'
    intro hex
    exact hex
  obtain ⟨m_eq, _, _, s, w_eq₁, _, _, _, _, _, _, hcl, _, _, _, _, hfin, hprism, _⟩ := h
  obtain ⟨m_eq', s', w_eq₁', hcl', hfin', hprism'⟩ :=
    same R.pFibration R.qFibration modelMap_identity modelMap_terminal
      ⟨m_eq, s, w_eq₁, hcl, hfin, hprism⟩
  exact ⟨F, J', m_eq', s', w_eq₁', ⟨Hc, hHc⟩, hJ', hmove, hcl', hfin', hprism'⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
