module

import all Examples.OriginalHemisphereJointPrism
import all HigherToposTheory.Chapter6.OriginalHemisphereJointFaces

/-! Whole last-vertex triangle at the winding probe for the actual degree-one `B(ℤ/2) → *` example. -/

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

/-- The whole composition prism at the common vertex on a nonidentity winding probe. -/
theorem degreeOne_jointSpherePrism_last :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let M := (Δ[0] : SSet.{1})
    let T := largeHom A (universalSource p q 0)
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ f : Pt ⟶ sliceEnrichedMapping A.val (universalSource p q 0).val,
      let v := ((SSet.uliftFunctor.{1,0}).map f ▷ (M ⊗ M)) ▷ (Δ[2] : SSet.{1})
      (sliceSimplicialMappingHomEquiv _ _ _ (f ≫ jointMapping p q A 0)).left =
        fst _ _ ≫ productTranslation.left ∧
      v ≫ ((T ◁ (M ◁ sphereLast 0)) ▷ Δ[2]) ≫ jointSpherePrism p q A 0 J =
        v ≫ (fst T (M ⊗ M) ▷ Δ[2]) ≫ compositionPrism (V := C Pt)
          (A := A) (B := universalSource p q 0) (C := midBoundaryObj q) J
          (firstLeg p q 0 ≫ probePostcompose (V := C Pt) (A := universalSource p q 0)
            (B := preBoundaryObj p q) (C := midBoundaryObj q) (nextLeg p q)) := by
  intro p A J M T
  obtain ⟨hne, f, hf, _⟩ := degreeOne_jointProductFamily
  refine ⟨hne, f, hf, ?_⟩
  rw [jointSpherePrism_last]

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
