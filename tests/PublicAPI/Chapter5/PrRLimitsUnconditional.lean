module

import HigherToposTheory

/-! Public import checks for HTT Proposition 5.5.3.3(1) at the universe of `Pr^R` and HTT
Theorem 5.5.3.18. -/

example : List Lean.Name :=
  [``HigherToposTheory.PrRClassification.opEdge,
   ``HigherToposTheory.PrRClassification.transpose,
   ``HigherToposTheory.PrRClassification.opEdge_opEdge,
   ``HigherToposTheory.PrRClassification.comp_eq_opEdge,
   ``HigherToposTheory.PrRClassification.opEdge_surjective,
   ``HigherToposTheory.PrRClassification.factorsThrough_prR_op_iff,
   ``HigherToposTheory.PrRClassification.edge_iff,
   ``HigherToposTheory.presentableFibrationClassification,
   ``HigherToposTheory.ClassifiesCartesianFibration.isPresentableFibration_iff_factorsThrough_prR,
   ``HigherToposTheory.isClosedUnderSmallLimitDiagrams_prR,
   ``HigherToposTheory.admitsSmallLimits_prR_and_preservesSmallLimits_ι]
