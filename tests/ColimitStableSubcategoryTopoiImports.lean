module

import HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi

/-!
The module on presentable full subcategories of ∞-topoi alone gives its public names.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``IsInfinityTopos.of_isFullyFaithful,
    ``IsInfinityTopos.fullSubcategory_of_isPresentableQuasicategory]
