module

import HigherToposTheory

-- DerivedEnrichedWeakEquivalences
open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``enrichedWeakEquivalencesAlong_derived_iff,
  ``derivedEnrichedWeakEquivalences_isStableUnderFilteredColimits,
  ``derivedEnrichedWeakEquivalences_perfect]
