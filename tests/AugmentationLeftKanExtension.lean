module

import HigherToposTheory.Chapter6.AugmentationLeftKanExtension

open HigherToposTheory AugmentedParallelPair

example : List Lean.Name :=
  [``AugmentedParallelPair, ``indexInclusion, ``augmentationHomEquiv, ``incomingHomEquiv,
    ``augmentationComma, ``augmentationEndpoint, ``augmentationIndex,
    ``augmentedSimplicialObjectAugmentation, ``augmentationIndex_inclusion,
    ``isIso_rightMappingSpaceMap_augmentation, ``augmentationUnit, ``augmentationUnit_square,
    ``augmentationUnit_component, ``isIso_augmentationUnit_of_isLeftKan]
