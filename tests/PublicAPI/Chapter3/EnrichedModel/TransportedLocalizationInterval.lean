module

import HigherToposTheory

/-!
# Public API check for `TransportedLocalizationInterval`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.walkingIsomorphismIso
  , ``HigherToposTheory.EnrichedModel.walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism
  , ``HigherToposTheory.EnrichedModel.walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism_comp_inv
  , ``HigherToposTheory.EnrichedModel.liftLocalizationEquivalence
  , ``HigherToposTheory.EnrichedModel.liftLocalizationInterval_comp_liftLocalizationEquivalence
  , ``HigherToposTheory.EnrichedModel.EnrichedLocalizationInterval
  , ``HigherToposTheory.EnrichedModel.cofibration_liftLocalizationInterval
  , ``HigherToposTheory.EnrichedModel.weakEquivalence_liftLocalizationEquivalence
  , ``HigherToposTheory.EnrichedModel.transportLocalizationInterval
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.transportLocalizationInterval_of_base
  , ``HigherToposTheory.EnrichedModel.enrichedLocalizationIntervalMap
  , ``HigherToposTheory.EnrichedModel.toEnrichedLocalization_intervalMap
  , ``HigherToposTheory.EnrichedModel.enrichedLocalizationCell_intervalMap
  , ``HigherToposTheory.EnrichedModel.localizationDiagramIntervalComparison
  , ``HigherToposTheory.EnrichedModel.weakEquivalence_enrichedLocalizationIntervalMap
  , ``HigherToposTheory.EnrichedModel.largeLocalizedDiagramIntervalComparison
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.exists_extension_largeLocalizedDiagram_iff
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.largeLocalizedDiagram_precomp_injective
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.largeLocalizedDiagram_precomp_range
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_iff_of_interval
  , ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_of_interval
  ]
