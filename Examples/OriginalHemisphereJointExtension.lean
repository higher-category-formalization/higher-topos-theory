module

import all Examples.OriginalHemisphereJointTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereJointExtension

/-! Extension at the winding probe for the actual degree-one `B(ℤ/2) → *` example. -/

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
/-- The winding probe lifts to the full Hom and extends to the cone. The
apex face and the strict comparison are evaluated on that same probe. -/
theorem degreeOne_jointExtension :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let l := jointLongLift p q A 0 J
    let c := jointLongComparison p q A 0 J
    let K := toKanHomotopyCategory.{1}
    productTranslationClass.hom ≠ 𝟙 _ ∧ IsIso (K.map l) ∧ IsIso (K.map c) ∧
    ∃ f : Pt ⟶ sliceEnrichedMapping A.val (universalSource p q 0).val,
      let v := (SSet.uliftFunctor.{1,0}).map f
      let m := sliceSimplicialMappingHomEquiv _ _ _ f
      (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A 0)).left =
        fst _ _ ≫ productTranslation.left ∧
      v ≫ l ≫ jointApexRestriction p q A 0 J = v ≫ fixedPointFamily J A (universalSource p q 0) ∧
      v ≫ c ≫ pullback.fst _ _ = jointProbe p q A 0 J m.left (Over.w m) := by
  intro p A J l c K
  obtain ⟨hne, f, hf, _⟩ := degreeOne_jointProductFamily
  have hJ : categoricalEquivalences J := ambientSliceChart_equivalence ambientPt
  refine ⟨hne, jointLongLift_isIso p q A 0 J hJ, jointLongComparison_isIso p q A 0 J hJ,
    f, hf, ?_, ?_⟩
  · rw [show l = _ from rfl, jointLongLift_apex]
  · rw [show c = _ from rfl, jointLongComparison_family, jointSourceFamily_apply]

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
