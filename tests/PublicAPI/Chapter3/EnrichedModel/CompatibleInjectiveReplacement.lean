module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.isInjectivelyFibrant_whiskerRight_of_sharedGenerators,
    ``HigherToposTheory.diagramGenerators_le_map_of_pointwise_essImage,
    ``HigherToposTheory.isHomotopyLimit_limitCone_iff_exists_replacement,
    ``HigherToposTheory.isCardinalPresentable_le_essImage_of_strongGenerator,
    ``HigherToposTheory.EnrichedModel.fullyFaithful_changeBaseLift,
    ``HigherToposTheory.EnrichedModel.changeBaseLift_exists_replacement_of_sharedGenerators]
