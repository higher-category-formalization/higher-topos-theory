module

import HigherToposTheory

-- Filtered enriched localizations are homotopy colimits (HTT Proposition A.3.5.10)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.EnrichedFiltration.isHomotopyColimit_localizedCocone_of_unit]
