module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.FunctorAccessibility

-- HTT Proposition 5.4.4.3 and Proposition 5.5.3.6
example : List Lean.Name := [
  ``exists_compactPresentation,
  ``IsKappaAccessibleQuasicategory.exists_functorQuasicategory,
  ``IsAccessibleQuasicategory.functorQuasicategory,
  ``IsPresentableQuasicategory.functorQuasicategory,
  ``IsPresentableQuasicategory.functorQuasicategoryInAmbient,
  ``IsIndPresentableQuasicategory.functorQuasicategory,
  ``IsIndAccessible.functorQuasicategory,
  ``IsIndAccessible.functorQuasicategory_admitsSmallColimits]
