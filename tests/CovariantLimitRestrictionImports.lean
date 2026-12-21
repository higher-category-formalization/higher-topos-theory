module

import HigherToposTheory.Chapter5.CovariantLimitRestriction

/-! Check the named public criteria and both maps of the original cone. -/

open HigherToposTheory.CovariantLimitRestriction

example : List Lean.Name := [
  ``covariantHEquivalences_iff_isSectionEquivalence,
  ``isSectionEquivalence_homMk_iff,
  ``covariantHEquivalence_tfae,
  ``isLimitDiagram_restrict_of_covariantHEquivalences,
  ``preservesLiftedLimits_of_covariantHEquivalences,
  ``restrictLimitCone_diagram,
  ``restrictLimitCone_apex]
