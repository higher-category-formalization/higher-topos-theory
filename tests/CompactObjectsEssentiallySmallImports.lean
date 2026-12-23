module

import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall

open HigherToposTheory

-- HTT Remark 5.4.2.11
example : List Lean.Name :=
  [``isEssentiallySmallQuasicategory_iff_small_isomorphismClasses,
   ``isEssentiallySmallQuasicategory_iff_exists_smallModel,
   ``IsEssentiallySmallQuasicategory.fullSubcategory_mono,
   ``isEssentiallySmallQuasicategory_kappaCompactObjects_of_le,
   ``IsAccessibleQuasicategory.isEssentiallySmallQuasicategory_kappaCompactObjects,
   ``IsAccessibleQuasicategory.exists_smallModel_kappaCompactObjects]
