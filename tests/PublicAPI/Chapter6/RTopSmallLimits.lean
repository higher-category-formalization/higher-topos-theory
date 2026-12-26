module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter6.RTopSmallLimits`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.RTopSmallLimits.exists_isInfinityColimit_op
  , ``HigherToposTheory.RTopSmallLimits.admitsSmallLimits_rTop
  ]
