module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name := [
  ``rightConePointRestriction,
  ``rightConeComparisonFromSlice,
  ``limitConeApexIso_eq_rightConeSliceIso,
  ``comp_of_face_comparisons,
  ``map_comp_face_comparison
]
