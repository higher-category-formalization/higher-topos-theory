module

import HigherToposTheory

-- ConnectiveSliceTruncatedDescent (HTT Lemma 7.2.1.13)
example : List Lean.Name :=
  [``HigherToposTheory.ConnectiveSliceTruncatedDescent.isTruncatedObject_sliceRightAdjoint,
    ``HigherToposTheory.ConnectiveSliceTruncatedDescent.isFullyFaithful_truncatedObjectsMap_sliceRightAdjoint,
    ``HigherToposTheory.ConnectiveSliceTruncatedDescent.categoricalEquivalences_truncatedObjectsMap_sliceRightAdjoint,
    ``HigherToposTheory.ConnectiveSliceTruncatedDescent.lemma_7_2_1_13]
