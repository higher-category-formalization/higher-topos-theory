module

import all Examples.OriginalHemisphereJointExtension
import all HigherToposTheory.Chapter6.OriginalHemisphereJointPrism

/-! Sphere composition prism at the winding probe for the actual degree-one `B(ℤ/2) → *` example. -/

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

/-- Both faces of the double cone evaluated on the nonidentity winding probe. -/
theorem degreeOne_jointSpherePrism :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let T := largeHom A (universalSource p q 0)
    let M := (Δ[0] : SSet.{1})
    let K := Sphere.{1} 0
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ f : Pt ⟶ sliceEnrichedMapping A.val (universalSource p q 0).val,
      let v := (SSet.uliftFunctor.{1,0}).map f
      (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A 0)).left =
        fst _ _ ≫ productTranslation.left ∧
      ∃ F : fatJoin T (fatJoin M K) ⟶ _,
        fatJoinInr _ _ ≫ F = fatJoin.map (𝟙 M) (jointLeft 0) ≫ jointInitialCone p q 0 J ∧
        fatJoin.map v (𝟙 M) ≫ fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F =
          fatJoin.map v (𝟙 M) ≫ jointConeOf (fixedPointFamily J A (universalSource p q 0)) ∧
        fatJoin.map v (𝟙 K) ≫ fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F =
          fatJoin.map v (𝟙 K) ≫ fatJoin.map (𝟙 T) (jointLeft 0) ≫ jointProbeCone p q A 0 J := by
  intro p A J T M K
  obtain ⟨hne, f, hf, _⟩ := degreeOne_jointProductFamily
  obtain ⟨F, _, hb, hs, hl⟩ := exists_jointSphereDoubleCone p q A 0 J
  refine ⟨hne, f, hf, F, hb, ?_, ?_⟩
  · rw [hs]
    rfl
  · rw [hl]

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
