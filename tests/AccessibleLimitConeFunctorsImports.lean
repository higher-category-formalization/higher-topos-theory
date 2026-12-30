module

import HigherToposTheory.Chapter6.AccessibleLimitConeFunctors
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility

/-!
The modules on accessible full subcategories of functors give their public names.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_reflective,
    ``IsInfinityTopos.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram,
    ``IsInfinityTopos.isIndAccessible_functorsSendingToLimitCones,
    ``IsInfinityTopos.isIndAccessible_colimitPreservingFunctors,
    ``IsInfinityTopos.isPresentableQuasicategory_colimitPreservingFunctors]
