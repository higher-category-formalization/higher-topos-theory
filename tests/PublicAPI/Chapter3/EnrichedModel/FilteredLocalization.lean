module

import HigherToposTheory

-- Filtered enriched categories and their localizations (HTT A.3.5.7 and A.3.5.8)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.EnrichedFiltration,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.stageι,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.rank_stageVal_le,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.stageCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitStageCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.localizedCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCoconeOfUnit]
