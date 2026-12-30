module

import HigherToposTheory

-- HTT Corollary 7.2.2.30 with the printed hypotheses
example : List Lean.Name := [
  ``HigherToposTheory.IsInfinityTopos.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE,
  ``HigherToposTheory.IsInfinityTopos.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE,
  ``HigherToposTheory.IsInfinityTopos.hasHomotopyDimensionLE_of_hasAbelianCohomologicalDimensionLE,
  ``HigherToposTheory.IsInfinityTopos.hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE,
  ``HigherToposTheory.IsInfinityTopos.homotopyDimension_cohomologicalDimension]
