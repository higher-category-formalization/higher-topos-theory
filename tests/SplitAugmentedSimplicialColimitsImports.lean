module

import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits

open HigherToposTheory

example : List Lean.Name :=
  [``EndpointSimplexCategory.Hom, ``EndpointSimplexCategory.inclusion,
    ``EndpointSimplexCategory.augmentationInclusion,
    ``EndpointSimplexCategory.augmentationInclusion_point,
    ``EndpointSimplexCategory.isCofinal_ordinaryIndexInclusion,
    ``AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension]
