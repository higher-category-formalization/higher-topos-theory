module

import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationCounterexample

open HigherToposTheory

example : List Lean.Name :=
  [``GaloisModel.modelStructure, ``GaloisModel.isFibrant_iff, ``GaloisModel.fibration_iff,
   ``GaloisModel.isEquivalence_leftDerived,
   ``GaloisModel.map_inf_of_multiplicationPreservesHomotopyColimits,
   ``isCombinatorialModelCategory_of_small,
   ``multiplicationPreservesHomotopyColimits_trivialModelStructure,
   ``exists_quillenEquivalence_not_multiplicationPreservesHomotopyColimits,
   ``not_multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence,
   ``not_forall_multiplicationPreservesHomotopyColimits_iff_of_quillenEquivalence]
