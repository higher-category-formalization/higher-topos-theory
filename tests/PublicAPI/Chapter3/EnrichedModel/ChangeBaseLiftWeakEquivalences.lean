module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.baseChange_inverts_weakEquivalences,
    ``HigherToposTheory.EnrichedModel.localizedBaseChangeOfWeakEquivalences,
    ``HigherToposTheory.EnrichedModel.localizedBaseChangeOfWeakEquivalencesIso,
    ``HigherToposTheory.EnrichedModel.localizedUnderlyingChangeBase,
    ``HigherToposTheory.EnrichedModel.localizedUnderlyingChangeBase_naturality,
    ``HigherToposTheory.EnrichedModel.isEnrichedWeakEquivalence_transport_of_base,
    ``HigherToposTheory.EnrichedModel.enrichedWeakEquivalences_changeBaseLift,
    ``HigherToposTheory.EnrichedModel.localizedEnrichedEquivalence_changeBaseLift,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_changeBaseLift,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.changeBaseLift_preservesHomotopyLimit_topCone_of_base]
