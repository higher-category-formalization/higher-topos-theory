module

import HigherToposTheory

-- HTT Theorem A.3.5.15 from HTT Lemma A.3.5.14
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.enrichedTensorRight,
    ``HigherToposTheory.EnrichedModel.tensorMap_comp_id,
    ``HigherToposTheory.EnrichedModel.enrichedWeakEquivalences_enrichedTensorRight_map,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_enrichedTensorRight_map,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensor,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensorStageMap,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.enrichedWeakEquivalences_tensorStageMap,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensor_rank_tensorFamily,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensorStageEquiv,
    ``HigherToposTheory.EnrichedModel.enrichedLocalizationCell_tensorLocalizationMap,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensorLocalizedStageMap,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.tensorLocalizedStageTrans,
    ``HigherToposTheory.EnrichedModel.EnrichedFiltration.localizedStageLeg_tensorLocalizationMap,
    ``HigherToposTheory.EnrichedModel.grothLocalizationToColimit,
    ``HigherToposTheory.EnrichedModel.localizedStageLeg_grothLocalizationToColimit,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.enrichedModel_exists_trivialCofibrationGenerators,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_comparison_colimitCocone,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_grothLocalizationToColimit,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.isHomotopyColimit_tensorRight_of_tensorLocalizationLemma,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.isHomotopyColimit_tensorRight]
