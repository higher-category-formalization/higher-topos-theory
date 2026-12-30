module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [ ``modelLocalizationComparison_inverts,
    ``modelLocalizationComparison,
    ``modelLocalizationComparisonIso,
    ``modelLocalizationComparisonLifting,
    ``modelLocalizationComparison_map_bijective,
    ``modelLocalizationComparison_imageHom_bijective,
    ``SharedSmallCore.imageModelStructure_preservesWeakEquivalences,
    ``SharedSmallCore.imageModelStructure_localization_map_bijective ]
