module

import HigherToposTheory.Chapter1.WeakExponentialMappingPullback

open HigherToposTheory

example : List Lean.Name :=
  [``PresentsHomotopyProduct, ``MultiplicationPreservesHomotopyColimits,
    ``tensorProduct_presentsHomotopyProduct,
    ``StandardWeakExponentialSpan.localizedEvaluation,
    ``StandardWeakExponentialSpan.mappingProductLeg_homEquiv_symm,
    ``StandardWeakExponentialSpan.mappingPullback_trivialFibrations,
    ``StandardWeakExponentialSpan.mappingPullback_kanComplex,
    ``StandardWeakExponentialSpan.mappingPullback_fst_hasSimplicialHomotopyInverse,
    ``StandardWeakExponentialSpan.isWeakExponential_iff_mappingPullback]
