module

import all Examples.OriginalHemisphereJointPullback
import all HigherToposTheory.Chapter6.OriginalHemisphereJointTransport

/-! Joint transport for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve BifibrantSliceMappingComparison CartesianMonoidalCategory

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 3600000 in
/-- Test the joint restriction at every probe in the moving degree-one
example, on the very same source as the hemisphere restrictions. -/
theorem degreeOne_jointTransport :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p' := modelMap R.p
    let q' := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{0}) R.target)
    let e := triangleEdgeInSlice ambientTriangle
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ b : D _⦋0⦌,
        IsIso (toKanHomotopyCategory.map
          (jointExtensionMap (jointChartEdge p' q' CZ) 0 (jointStart p' q' 0 CZ) b)) ↔
        IsIso (toKanHomotopyCategory.map (jointExtensionMap e 0 (jointEnd e 0 _ s) b)) := by
  intro R hp hq p' q' CZ e D
  refine ⟨productTranslation_changesComponent, ?_⟩
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj, Category.comp_id]
  let J'R : nerve (modelObject R.X) ⟶ boundarySlice e := J'
  have hJ'R : J'R ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J' (strictHemisphereSource p' q' 0) = strictChartVertex J' sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex J'R (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J' sourceTest := same modelMap_identity modelMap_terminal
  have h := R.exists_originalHemisphereJointCylinder ambientTriangle 0 F Hc hHc J'R hJ'R
  dsimp only at h
  rw [ha] at h
  obtain ⟨a₀, _, _, T, G, s, _, _, _, ha₀, _, _, ht₀, ht, _, _, hg, _, hstart, hend, hrest⟩ := h
  exact ⟨F, J', s, ⟨Hc, hHc⟩, hJ', hrest,
    jointExtensionMap_iff_of_retained p' q' 0 CZ e a₀ ha₀ _ s G T hg hstart ht₀ hend ht⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
