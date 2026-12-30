module

import HigherToposTheory.Chapter6.PresentableNCategories

open HigherToposTheory

-- HTT Remark 6.4.2.2
example : List Lean.Name :=
  [``exists_isNCategory_isPresentable_not_isEssentiallySmall,
   ``forall_isNCategory_isEssentiallySmall_iff,
   ``exists_isNCategory_equivalence_truncatedObjects_spaces,
   ``isPresentableQuasicategory_nerve_type,
   ``isIndAccessible_and_admitsSmallColimits_nerve_type,
   ``not_isEssentiallySmallQuasicategory_nerve_type,
   ``not_isEssentiallySmallQuasicategory_truncatedObjects_spaces,
   ``not_isEssentiallySmallQuasicategory_of_functor_to_type,
   ``exists_categoricalEquivalences_truncatedObjects_zero_spaces_nerve_type,
   ``IsNTopos.isPresentableQuasicategory]

-- The import alone suffices to evaluate both sentences of the remark at a given `n`.
example : ¬ ∀ X : SSet.{1}, IsNCategory 2 X → IsIndAccessible.{0} X →
    PresheafAmbient.AdmitsSmallColimits.{0, 1} X → IsEssentiallySmallQuasicategory.{0} X := by
  rw [forall_isNCategory_isEssentiallySmall_iff]
  decide
