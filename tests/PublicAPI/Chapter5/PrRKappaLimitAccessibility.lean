module

import HigherToposTheory

open HigherToposTheory

-- The accessibility step in the proof of HTT Proposition 5.5.7.6
example : List Lean.Name := [
  ``HasKappaCompactRepresentatives,
  ``hasKappaCompactRepresentatives_of_isAccessible,
  ``isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits,
  ``generatesUnderSmallColimits_cartesianSections,
  ``isKappaAccessibleQuasicategory_cartesianSections_of_leftAdjoints,
  ``isKappaCompactlyGeneratedQuasicategory_cartesianSections,
  ``LimitCartesianSectionModel,
  ``limitOfPrRKappaIsKappaAccessible,
  ``largePrRKappa_hasSmallLimits_and_preserves_of_cartesianSectionModel]
