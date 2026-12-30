module

import HigherToposTheory

-- HTT Remark 6.3.5.7, the comparison with the mapping space in LTop under X.
example : List Lean.Name := [
  ``HigherToposTheory.exists_equivalence_leftMappingSpace_lTop_slice_slice,
  ``HigherToposTheory.exists_equivalence_leftMappingSpace_lTop,
  ``HigherToposTheory.IsSliceComparison,
  ``HigherToposTheory.IsSliceComparison.unique,
  ``HigherToposTheory.component_eq_iff_exists_matchesSections,
  ``HigherToposTheory.homMk_eq_of_matchesSections]
