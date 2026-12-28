module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``FilteredSpaceColimitConeFamily,
  ``FilteredSpaceColimitConeFamily.exists_comparison,
  ``FilteredSpaceColimitConeFamily.isLeftExact,
  ``isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies,
  ``areHomotopic_colimit_of_localization_diagonalComparison,
  ``isLeftExact_of_localizedFilteredSpaceColimitConeFamilies
]
