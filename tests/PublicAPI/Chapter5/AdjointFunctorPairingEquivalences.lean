module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 5.2.6.2 & Remark 5.2.6.4 (Hub #3581 / #4755):
-- actual pairing equivalences and homotopy-category comparison over Paired D C
example : List Lean.Name := [
  ``printedCovariantYonedaEmbedding,
  ``printedCovariantYonedaEmbedding_eq,
  ``printedCovariantYonedaEmbedding_vertex,
  ``printedCovariantYonedaRightMappingSpaceMap_geometric,
  ``printedCovariantYonedaEmbedding_isFullyFaithful,
  ``rightMappingPairing,
  ``leftMappingPairing,
  ``rightAdjointPairing_ι_eq_rightMappingPairing,
  ``leftAdjointPairing_ι_eq_leftMappingPairing,
  ``rightMappingPairing_isFullyFaithful,
  ``leftMappingPairing_isFullyFaithful,
  ``rightAdjointPairing_isFullyFaithful,
  ``leftAdjointPairing_isFullyFaithful,
  ``AdjunctionUnitTransformation.isUnit_iff_isIso_unitMappingSpaceMap,
  ``isQuasicategoryLeftAdjoint_iff_areHomotopic_mappingSpaceDiagram,
  ``rightAdjointPairing_isCategoricalEquivalence,
  ``categoricalEquivalences_rightAdjointPairing,
  ``leftAdjointPairing_isCategoricalEquivalence,
  ``categoricalEquivalences_leftAdjointPairing,
  ``pairedEndpoints_homotopyCategoryNatIso,
  ``adjointComparisonSection_homotopyCategoryNatIso,
  ``exists_adjointFunctorEquivalence_compatible_with_pairings,
  ``adjointComparisonSection_restrictBirepresentable_homotopyCategory]
