module

import HigherToposTheory

open HigherToposTheory

-- Unconditional presentability of τ≤k C and Disc(C) for presentable quasicategories (HTT 5.5.6.21)
example : List Lean.Name := [
  ``IsPresentableQuasicategory.isPresentableQuasicategory_truncatedObjects,
  ``IsPresentableQuasicategory.isOrdinaryPresentable_discreteObjectsCategory,
  ``IsPresentableQuasicategory.isLocallyPresentable_discreteObjectsCategory]
