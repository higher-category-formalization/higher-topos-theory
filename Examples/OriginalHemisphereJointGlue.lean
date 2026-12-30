module

import all Examples.OriginalHemisphereJointTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereJointGlue

/-! Joint opposite face and transported extension test for the actual degree-one `B(ℤ/2) → *` example. -/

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

set_option maxHeartbeats 2600000 in
/-- The opposite face is prescribed even after restriction to the
nonidentity winding translation. -/
theorem degreeOne_jointOpposite :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let T := largeHom A (universalSource p q 0)
    let M := (Δ[0] : SSet.{1})
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ f : Pt ⟶ sliceEnrichedMapping A.val (universalSource p q 0).val,
      let v := (SSet.uliftFunctor.{1,0}).map f
      (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A 0)).left =
        fst _ _ ≫ productTranslation.left ∧
      ∃ F : fatJoin T (fatJoin M (jointShape 0)) ⟶ _,
        fatJoinInr _ _ ≫ F = jointInitialCone p q 0 J ∧
        fatJoin.map v (𝟙 _) ≫ fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F =
          fatJoin.map v (𝟙 _) ≫ jointConeOf (fixedPointFamily J A (universalSource p q 0)) ∧
        fatJoin.map v (𝟙 _) ≫ fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F =
          fatJoin.map v (𝟙 _) ≫ jointProbeCone p q A 0 J := by
  intro p A J T M
  obtain ⟨hne, f, hf, _⟩ := degreeOne_jointProductFamily
  obtain ⟨F, _, hb, hs, hl⟩ := exists_jointDoubleCone p q A 0 J
  refine ⟨hne, f, hf, F, hb, ?_, ?_⟩
  · rw [hs]
    rfl
  · rw [hl]

set_option maxHeartbeats 3600000 in
/-- The transported joint test is invertible at all strict chart probes
for the same source that carries the two hemisphere restrictions. -/
theorem degreeOne_jointTransport_isIso :
    let R := ambientCommonTriangle
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{0}) R.target)
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ A : KanSlice (modelObject R.Z), IsIso (toKanHomotopyCategory.map
        (jointExtensionMap e 0 (jointEnd e 0 _ s) (chartVertex CZ A))) := by
  intro R hp hq CZ e
  obtain ⟨hne, F, J', s, hF, hJ', hs, ht⟩ := degreeOne_jointTransport
  have hCZ : categoricalEquivalences CZ := categoricalEquivalences.comp_mem _ _
    (ambientSliceChart_equivalence R.Z) (categoricalEquivalences.of_isIso _)
  exact ⟨hne, F, J', s, hF, hJ', hs,
    fun A => (ht _).mp (jointLongTest_isIso (modelMap R.p) (modelMap R.q) A 0 CZ hCZ)⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
