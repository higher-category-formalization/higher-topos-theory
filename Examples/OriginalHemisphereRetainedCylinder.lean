module

import all Examples.OriginalHemisphereRetainedTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereRetainedCylinder

/-! The evaluated transport for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private instance : Fibration (𝟙 BG) :=
  (fibration_iff _).2 ((fibrations SSet.{0}).id_mem BG)

set_option maxHeartbeats 2800000 in
/-- No chart or source point is assumed. The Cartesian pullback functor
and a lift through the boundary projection give an actual evaluated
cylinder ending at the transported hemisphere source. -/
theorem degreeOne_evaluatedCylinder :
    let e := triangleEdgeInSlice ambientTriangle
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0)
      (T : (Δ[2] : SSet.{1}) ⊗ coherentIso.{1} ⟶ D)
      (G : fatJoin (Δ[0] : SSet.{1}) (Sphere 0) ⊗ coherentIso.{1} ⟶ D),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e (strictChartVertex J' sourceTest) ∧
      (fatJoin.map (𝟙 _) (sphereLast 0) ▷ coherentIso.{1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{1}) ≫
          (fatLastTriangle ▷ coherentIso.{1}) ≫ T ∧
      transportEnd _ coherentIso.x₁ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex ambientSecond) : Sphere 0 ⟶ D) _
          (sphereCoordinate e 0 _ s)).val := by
  intro e D
  obtain ⟨F, Hc, hHc⟩ := exists_slicePullbackFunctor spaces_arrowTarget_isCartesianFibration
    (SSet.yonedaEquiv.symm ambientFirst.edge)
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj, Category.comp_id]
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let J'R : nerve (modelObject R.X) ⟶ boundarySlice e := J'
  have hJ'R : J'R ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J' (strictHemisphereSource p' q' 0) = strictChartVertex J' sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex J'R (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J' sourceTest := same modelMap_identity modelMap_terminal
  have h := R.exists_originalHemisphereEvaluatedCylinder ambientTriangle 0 F Hc hHc J'R hJ'R
  dsimp only at h
  rw [ha] at h
  obtain ⟨_, _, _, T, G, s, _, _, _, _, ht, _, _, hg, _, _, hend, hrest⟩ := h
  exact ⟨F, J', s, T, G, ⟨Hc, hHc⟩, hJ', hrest, ht, hg, hend⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
