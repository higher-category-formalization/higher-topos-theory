module

import HigherToposTheory

open HigherToposTheory

-- Accessible localizations and presentability of accessible localizations (HTT 5.5.1.2, 5.5.1.6)
example : List Lean.Name := [
  ``naturallyEquivalent_iff_areHomotopic,
  ``IsQuasicategoryLeftAdjoint.isSmallKappaContinuous,
  ``exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction,
  ``IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
  ``accessibleLocalization_tfae,
  ``admitsSmallColimits_of_isLocalizationFunctor,
  ``IsPresentableQuasicategory.of_isLocalizationFunctor,
  ``IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
  ``IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous]
