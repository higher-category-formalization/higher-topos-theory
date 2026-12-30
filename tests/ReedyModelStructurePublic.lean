module

import HigherToposTheory

open HigherToposTheory.ReedyCategory

example : List Lean.Name :=
  [``HasTrivialEndomorphisms, ``HasTrivialEndomorphisms.op,
    ``hasTrivialEndomorphisms_toBookReedyCategory, ``simplexReedyCategory_hasTrivialEndomorphisms,
    ``matchingObjectMap, ``matchingObjectMap_π, ``matchingSquare,
    ``relativeMatchingMap, ``relativeMatchingMap_fst, ``relativeMatchingMap_snd,
    ``relativeMatchingMapOpIso,
    ``reedyCofibrations, ``reedyTrivialCofibrations,
    ``reedyFibrations, ``reedyTrivialFibrations,
    ``reedyFibrations_iff_op, ``reedyTrivialFibrations_iff_op,
    ``diagramWeakEquivalences_iff_op,
    ``reedyTrivialCofibrations_iff, ``reedyTrivialFibrations_iff,
    ``factor_middle_dom,
    ``hasLiftingProperty_of_relativeLatching_relativeMatching,
    ``hasLiftingProperty_of_reedyTrivialCofibration_reedyFibration,
    ``hasLiftingProperty_of_reedyCofibration_reedyTrivialFibration,
    ``hasFactorization_reedyTrivialCofibrations_reedyFibrations,
    ``hasFactorization_reedyCofibrations_reedyTrivialFibrations,
    ``reedyCofibrations_isStableUnderRetracts,
    ``reedyFibrations_isStableUnderRetracts,
    ``diagramWeakEquivalences_isStableUnderRetracts,
    ``diagramWeakEquivalences_hasTwoOutOfThreeProperty,
    ``reedyCategoryWithCofibrations, ``reedyCategoryWithFibrations,
    ``reedyCategoryWithWeakEquivalences,
    ``reedyModelCategory, ``reedyModelCategoryAxioms, ``exists_reedyModelCategory]
