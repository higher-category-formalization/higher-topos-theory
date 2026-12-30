module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name := [
  ``ModelTestPairs.simultaneous_surjectivity_presentation,
  ``ModelTestPairs.twoOutOfThree_of_presentablePairs,
  ``SharedSmallCore.imageWeakEquivalences,
  ``SharedSmallCore.imageWeakEquivalences_twoOutOfThree,
  ``SharedSmallCore.imageWeakEquivalences_modelTests,
  ``SharedSmallCore.imageModelStructure,
  ``SharedSmallCore.imageGenerators_rlp_llp_map_iff,
  ``SharedSmallCore.imageModelStructure_map_iff,
  ``SharedSmallCore.imageModelStructure_generators,
  ``SharedSmallCore.imageModelStructure_weakEquivalences_cardinalFiltered,
  ``SharedSmallCore.imageModelStructure_weakEquivalences_filtered_of_aleph0,
  ``SharedSmallCore.imageModelStructure_weakEquivalences_mappedFilteredColimit,
  ``evaluation_preservesCardinalPresentable_of_small_shape,
  ``exists_joint_surjectivity_presentation,
  ``SharedSmallCore.imageModelStructure_weakEquivalences_oldSmallFiltered,
  ``SharedSmallCore.imageModelStructure_weakEquivalences_filtered
]
