module

import HigherToposTheory

-- The umbrella import alone must expose the right mapping composition choices API (HTT Remark 1.2.2.4).
example : List Lean.Name := [
  ``HigherToposTheory.trivialKanFibrations_mappingPath_target_of_weakEquivalence,
  ``HigherToposTheory.rightMappingComposablePair,
  ``HigherToposTheory.rightMappingPairHorn,
  ``HigherToposTheory.rightMappingHornFillers,
  ``HigherToposTheory.rightMappingOuterEdge,
  ``HigherToposTheory.rightMappingCompositionInclusion,
  ``HigherToposTheory.rightMappingCompositionChoices,
  ``HigherToposTheory.rightMappingCompositionOfVertex,
  ``HigherToposTheory.rightMappingCompositionChoices_trivialFibration,
  ``HigherToposTheory.rightMappingCompositionChoices_contractible,
  ``HigherToposTheory.rightMappingCompositionChoices_nonempty,
  ``HigherToposTheory.exists_rightMappingComposition,
  ``HigherToposTheory.rightMappingComposition_homotopic,
  ``HigherToposTheory.rightMappingSpaceEdge,
  ``HigherToposTheory.rightMappingSpaceEdge_eq_vertexEquiv,
  ``HigherToposTheory.rightMappingComposition_homotopyCategory]
