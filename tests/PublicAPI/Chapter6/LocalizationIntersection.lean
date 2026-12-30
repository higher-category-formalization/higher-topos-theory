module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.IsAccessibleLeftExactLocalizationEndofunctor,
  ``HigherToposTheory.localizationIntersection,
  ``HigherToposTheory.localizationIntersection_unique,
  ``HigherToposTheory.localizationIntersection_le,
  ``HigherToposTheory.LocalizationUnit.isIso_precompose_of_mem_localizationIntersection,
  ``HigherToposTheory.LocalizationUnit.bijective_homMk_comp_of_mem_localizationIntersection,
  ``HigherToposTheory.IsLocalizationMorphism.isIso_homMk_of_mem,
  ``HigherToposTheory.isLocalizationEndofunctor_of_isLocalizationMorphism,
  ``HigherToposTheory.isAccessibleLeftExactLocalizationEndofunctor_of_suffices]
