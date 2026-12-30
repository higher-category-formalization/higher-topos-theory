module

import HigherToposTheory

-- Cross-rank marks and exact colimits in filtered enriched localization (HTT A.3.5.8)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.EnrichedFiltration.StageUpperBounds,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.StageMarkComponent,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.expandedFamily,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.expandedLocalizedStageLeg,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.expandedLocalizedCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitExpandedLocalizedCocone,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.expandedToLocalized,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimit_localizedCocone_iff_isIso_expandedToLocalized,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isIso_expandedToLocalized_of_connected,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCoconeOfConnected,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCoconeOfDirected,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCoconeOfComparable,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isColimitLocalizedCoconeOfEpi,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.isEmpty_isColimit_localizedCocone_of_disconnected,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.TwoRank,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.twoObjCat,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.twoObjFiltration,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.crossRankMark,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.isColimit_localizedCocone_crossRank_iff,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.not_isIso_localizedClassifiedEdge_crossRank,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.not_weakEquivalence_toEnrichedLocalization_crossRank,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.not_weakEquivalence_expandedToLocalized_crossRank,
    ``HigherToposTheory.EnrichedModel.CrossRankCounterexample.isEmpty_isColimit_localizedCocone_crossRank,
    ``HigherToposTheory.EnrichedModel.isExcellentModelCategory_moduleCat,
    ``HigherToposTheory.EnrichedModel.not_weakEquivalence_initial_to_unit_moduleCat,
    ``HigherToposTheory.EnrichedModel.refute_remark_A_3_5_8_moduleCat]
