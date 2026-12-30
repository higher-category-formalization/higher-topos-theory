module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- The middle vertical equivalence `F₀(id_c) ≃ lim_{D ∈ S} F₀(D)` of HTT Remark 6.2.2.15
example : List Lean.Name := [
  ``sievePullbackSection_restrict_sieve,
  ``isLimitDiagram_overSieveValueCone_sieveLimitPresheaf,
  ``isIso_overSieveLimitComparisonAt_sieveLimitPresheaf,
  ``isLimitDiagram_overSieveValueCone_sieveLimitPresheafOfSieve,
  ``isIso_overSieveLimitComparisonAt_sieveLimitPresheafOfSieve
]
