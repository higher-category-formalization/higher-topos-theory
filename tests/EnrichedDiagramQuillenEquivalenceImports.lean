module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenReduction

open HigherToposTheory.EnrichedFunctorCategory

example : List Lean.Name :=
  [``freeExtension_unit_component, ``freeRelativeExtensionUnitPushout_ι,
    ``relativeExtensionUnit_mem_of_projectiveCofibration,
    ``extensionUnit_mem_of_projectiveInitialCofibration,
    ``localizedRestrictionComparison, ``localizedRestrictionCompIso,
    ``modelLocalizedRestrictionComparison,
    ``projectiveRightDerivedIso, ``injectiveLeftDerivedIso,
    ``restriction_reflects_diagramWeakEquivalences,
    ``localizedRestriction_isEquivalence_of_locallyTrivialCofibration,
    ``OriginalDiagramQuillenEquivalences,
    ``exists_originalDiagramQuillenEquivalences_of_localizedRestriction,
    ``enrichedDiagramRestrictionQuillenEquivalences]
