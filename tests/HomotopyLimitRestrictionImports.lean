module

import HigherToposTheory.Chapter1.HomotopyLimitRestriction

/-! The homotopy limit predicate and its lower-retraction comparisons are
available from the individual module. -/

open HigherToposTheory

example : List Lean.Name := [
  ``IsInjectivelyFibrant,
  ``InjectiveFibrantReplacement,
  ``InjectiveFibrantReplacement.comparison_whisker,
  ``IsHomotopyLimit,
  ``exists_injectiveFibrantReplacement,
  ``isHomotopyLimit_iff_of_injectiveReplacement,
  ``lowerRetractionAdjunction,
  ``injectiveFibrations_whiskerLeft_of_adjunction,
  ``isHomotopyLimit_whisker_iff_of_lowerRetraction,
  ``isHomotopyLimit_limitMap_iff_of_lowerRetraction]
