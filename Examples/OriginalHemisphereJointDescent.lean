module

import all Examples.OriginalHemisphereJointGlue
import all HigherToposTheory.Chapter6.OriginalHemisphereJointDescent

/-! Global descent for the actual degree-one `B(ℤ/2) → *` example. -/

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

/-- Restriction over the transported joint cone lifts all monomorphisms,
not just those in the chart, in the moving degree-one example. -/
theorem degreeOne_jointRestriction :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      trivialKanFibrations (fatOvercategoryChange (r := jointDiagram e 0)
        (jointGlue e 0 (jointEnd e 0 _ s)) (fatJoinInr _ _) (𝟙 _)
          (by rw [Category.comp_id, jointGlue_base])) := by
  intro R hp hq e
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{0}) R.target)
  obtain ⟨hne, F, J', s, hF, hJ', hs, ht⟩ := degreeOne_jointTransport_isIso
  have hCZ : categoricalEquivalences CZ := categoricalEquivalences.comp_mem _ _
    (ambientSliceChart_equivalence R.Z) (categoricalEquivalences.of_isIso _)
  exact ⟨hne, F, J', s, hF, hJ', hs, jointRestriction_trivial 0 CZ hCZ e _ ht⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
