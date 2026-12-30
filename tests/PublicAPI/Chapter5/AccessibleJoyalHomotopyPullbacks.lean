module

import HigherToposTheory

open HigherToposTheory

-- κ-cofinal images and accessible Joyal homotopy pullbacks (HTT 5.4.6.3, 5.4.6.5, 5.4.6.6)
example : List Lean.Name :=
  [``exists_equivalent_images_of_isKappaCofinal,
    ``IsJoyalHomotopyCartesian.filtered_and_kappaCofinal,
    ``IsJoyalHomotopyCartesian.accessibility, ``IsAccessibleFunctorInAmbient]

-- Saturated arrow categories and localizations at small sets (HTT 5.5.5.9, 5.5.4.15)
example : List Lean.Name :=
  [``LocalEquivalences.smallGeneration_iff_isPresentable_saturatedArrows,
    ``LocalEquivalences.isSmallGeneratedSaturated_iff_exists_family,
    ``LocalEquivalences.isSmallGeneratedSaturated_iff_isPresentableQuasicategory_saturatedArrows,
    ``LocalEquivalences.exists_accessibleSmallSetLocalization,
    ``LocalEquivalences.exists_smallSetLocalization, ``LocalEquivalences.localSubcategory,
    ``LocalEquivalences.HasLocalReplacements]
