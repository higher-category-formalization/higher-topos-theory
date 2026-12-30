module

import HigherToposTheory

-- LocalicCorollaryContract (HTT Corollary 6.3.6.7 for n ≤ 2, and the 6.3.6.7 contract)
example : List Lean.Name :=
  [``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_isLocalic_of_le_two,
    ``HigherToposTheory.LocalicAlgebraicComparison.IsEssSurjOnTruncated.mem_essImage,
    ``HigherToposTheory.satisfiesCorollary6367_of_isLocalic_of_le_two,
    ``HigherToposTheory.satisfiesCorollary6367_of_isLocalic_of_hasGerbeDelooping,
    ``HigherToposTheory.satisfiesCorollary6367_of_isLocalic,
    ``HigherToposTheory.isAlgebraic_of_isLocalic_of_le_two,
    ``HigherToposTheory.isAlgebraic_of_isLocalic_of_hasGerbeDelooping]
