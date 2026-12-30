module

import HigherToposTheory

-- CartesianClassifierCoefficientComparison (HTT 3.3.3.1)
example : List Lean.Name :=
  [``HigherToposTheory.cartesianClassifierPullback_rlp,
    ``HigherToposTheory.rightFibrationPointwiseEquivalence_classifierCoefficientMap,
    ``HigherToposTheory.cartesianClassifierCoefficientProvider,
    ``HigherToposTheory.isColimitDiagram_iff_cartesianSectionRestriction,
    ``HigherToposTheory.isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction]
