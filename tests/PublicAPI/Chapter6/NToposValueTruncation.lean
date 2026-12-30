module

import HigherToposTheory

open HigherToposTheory

-- The values of `G` are truncated, toward HTT Proposition 6.4.3.6
example : List Lean.Name := [
  ``isTruncatedObject_of_forall_isNEfficientGroupoid,
  ``isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid,
  ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff]
