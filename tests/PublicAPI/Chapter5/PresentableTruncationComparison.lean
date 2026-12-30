module

import HigherToposTheory

open HigherToposTheory

-- Truncation comparison for presentable quasicategories (HTT 5.5.6.18, 5.5.6.28)
example : List Lean.Name := [
  ``IsPresentableQuasicategory.admitsFiniteColimits_op_max,
  ``IsLeftExact.areHomotopic_truncation_comp_of_isPresentable,
  ``IsLeftExact.areHomotopic_truncation_comp_ι_of_isPresentable,
  ``IsLeftExact.exists_truncation_comp_of_isPresentable,
  ``TruncationReflection.exists_accessibleTruncationReflection,
  ``TruncationReflectionComparison.exists_truncationComparison,
  ``isLeftExact_of_isIso]
