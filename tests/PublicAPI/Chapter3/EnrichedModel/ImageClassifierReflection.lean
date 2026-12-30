module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [ ``imageHomotopyComparison,
    ``imageHomotopyComparison_map_bijective,
    ``imageHomotopyComparison_map_classifiedEdge,
    ``exists_source_iso_of_imageClassifierIso ]
