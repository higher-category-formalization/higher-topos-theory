module

import all Examples.OriginalHemisphereJointFiber
import all HigherToposTheory.Chapter6.OriginalHemisphereJointPullback

/-! Fixed-apex pullback equivalence for the actual degree-one `B(ℤ/2) → *` example. -/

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
/-- Recover the nonidentity winding probe from its two coherent legs,
using the inverse of the actual joint mapping-space comparison. -/
theorem degreeOne_jointPullback :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let c := jointFixedComparison p q A 0 J
    let K := toKanHomotopyCategory.{1}
    productTranslationClass.hom ≠ 𝟙 _ ∧ HasSimplicialHomotopyInverse c ∧
    ∃ (d : K.obj _ ⟶ K.obj (largeHom A A)) (g : Pt ⟶ sliceEnrichedMapping A.val A.val),
      let v := (SSet.uliftFunctor.{1,0}).map g
      (sliceSimplicialMappingHomEquiv _ _ _ g).left = fst _ _ ≫ productTranslation.left ∧
      d ≫ K.map c = 𝟙 _ ∧ K.map (v ≫ c) ≫ d = K.map v := by
  intro p A J c K
  obtain ⟨hne, _, _, _, g, hg, _⟩ := degreeOne_jointFiber
  have hJ : categoricalEquivalences J := ambientSliceChart_equivalence ambientPt
  have : IsIso (K.map c) := jointFixedComparison_isIso p q A 0 J hJ
  refine ⟨hne, jointFixedComparison_homotopyInverse p q A 0 J hJ, inv (K.map c), g, hg,
    IsIso.inv_hom_id _, ?_⟩
  rw [Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
