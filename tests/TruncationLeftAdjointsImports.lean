module

import HigherToposTheory.Chapter5.TruncationLeftAdjoints

/-! The declarations for HTT Corollary 5.5.6.22 are available from a narrow import. -/

example : List Lean.Name := [
  ``HigherToposTheory.truncationLeftAdjointPrecomposition,
  ``HigherToposTheory.truncationLeftAdjointPrecomposition_ι,
  ``HigherToposTheory.truncationLeftAdjointPrecomposition_isFullyFaithful,
  ``HigherToposTheory.truncationLeftAdjointPrecomposition_isCategoricalEquivalence,
  ``HigherToposTheory.truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory,
  ``HigherToposTheory.IsInfinityTopos.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence]
