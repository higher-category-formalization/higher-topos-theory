module

import HigherToposTheory

open HigherToposTheory

-- HTT Theorem 6.4.4.5 with clause (3), the `Cat_∞`-valued classifier (Hub #4244)
example : List Lean.Name :=
  [``TruncatedMorphismDescent.TruncatedCartesianFibrationClassifiedByLimitPreserving,
    ``TruncatedMorphismDescent.isLocalMorphismClass_iff_truncatedCartesianFibrationClassifiedByLimitPreserving,
    ``TruncatedMorphismDescent.truncatedMorphismDescent_classifier_tfae,
    ``TruncatedMorphismDescent.truncatedMorphismDescent_classifier_nat_tfae]
