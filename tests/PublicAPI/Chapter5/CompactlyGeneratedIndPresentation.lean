module

import HigherToposTheory

open HigherToposTheory

-- κ-compactly generated ∞-categories as Ind_κ-completions (HTT §5.5.7, after Definition 5.5.7.1)
example : List Lean.Name := [
  ``IsKappaCompactlyGeneratedQuasicategory.isKappaClosed_kappaCompactObjects,
  ``IsKappaCompactlyGeneratedQuasicategory.isKappaClosed_of_smallModel,
  ``IsKappaCompactlyGeneratedQuasicategory.exists_categoricalEquivalence_indObjects_of_smallModel,
  ``IsKappaCompactlyGeneratedQuasicategory.exists_smallModel_kappaCompactObjects,
  ``IsKappaCompactlyGeneratedQuasicategory.exists_minimal_smallModel_kappaCompactObjects,
  ``isKappaCompactlyGeneratedQuasicategory_indObjects,
  ``IsKappaCompactlyGeneratedQuasicategory.of_categoricalEquivalences,
  ``isKappaCompactlyGeneratedQuasicategory_iff_exists_indObjects]
