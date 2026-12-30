module

import HigherToposTheory.Chapter6.OvercategoryAccessibility

open HigherToposTheory

-- HTT Corollary 5.4.6.7
example : List Lean.Name :=
  [``isEssentiallySmallSpace_simplicialOvercategoryFiber,
   ``isLocallySmallQuasicategory_simplicialOvercategory_of_small,
   ``isKappaAccessibleQuasicategory_simplicialOvercategory_of_small,
   ``IsAccessibleQuasicategory.simplicialOvercategory,
   ``IsIndKappaAccessible.simplicialOvercategory,
   ``IsIndAccessible.simplicialOvercategory,
   ``IsIndKappaAccessible.fatOvercategory,
   ``IsIndAccessible.fatOvercategory,
   ``IsIndKappaAccessible.simplicialOvercategory_of_categoricalEquivalences,
   ``IsIndAccessible.simplicialOvercategory_of_categoricalEquivalences]
