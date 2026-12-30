module

import HigherToposTheory

open HigherToposTheory.EnrichedModel.CompatibleModelEnlargement

example : List Lean.Name :=
  [``preservesLimits,
    ``exists_injectiveFibrantReplacement_changeBaseLift,
    ``preservesHomotopyLimit_changeBaseLift,
    ``preservesHomotopyLimit_topCone_changeBaseLift,
    ``largeLocalizedDiagram_isHomotopyLimit_of_interval_of_preservesLimits]
