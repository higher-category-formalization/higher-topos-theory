module

import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationInvariance

open HigherToposTheory

example : List Lean.Name :=
  [``presentsHomotopyProduct_iff_of_weakEquivalence,
   ``presentsHomotopyProduct_iff_weakEquivalence_of_isRightProper,
   ``presentsHomotopyProduct_homEquiv_symm_iff, ``HomotopyProductPreservesHomotopyColimits,
   ``HomotopyProductPreservesHomotopyColimits.of_weakEquivalence,
   ``HomotopyProductPreservesHomotopyColimits.of_trivialFibration,
   ``MultiplicationPreservesHomotopyColimits.homotopyProduct,
   ``multiplicationPreservesHomotopyColimits_iff_homotopyProduct,
   ``homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence,
   ``forall_homotopyProductPreservesHomotopyColimits_iff_of_quillenEquivalence,
   ``multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence_of_isRightProper]
