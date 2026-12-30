module

import HigherToposTheory

-- TruncationLeftExactComparison
example : List Lean.Name :=
  [ ``HigherToposTheory.IsLeftExact.preservesTruncatedObjects,
    ``HigherToposTheory.IsLeftExact.areHomotopic_truncation_comp,
    ``HigherToposTheory.IsLeftExact.areHomotopic_truncation_comp_ι,
    ``HigherToposTheory.IsInfinityTopos.areHomotopic_truncation_comp ]

-- Canonical unit-compatible truncation comparison (HTT 5.5.6.28, 6.3.1.9)
example : List Lean.Name :=
  [ ``HigherToposTheory.AdjunctionUnitTransformation.along,
    ``HigherToposTheory.AdjunctionUnitTransformation.along_h,
    ``HigherToposTheory.truncation_comp_ι_eq,
    ``HigherToposTheory.IsLeftExact.existsUnique_truncationComparison,
    ``HigherToposTheory.IsLeftExact.isIso_truncationComparison,
    ``HigherToposTheory.IsLeftExact.existsUnique_truncationComparison_isIso,
    ``HigherToposTheory.IsInfinityTopos.existsUnique_truncationComparison_isIso ]
