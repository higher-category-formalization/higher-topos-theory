module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name := [
  ``unbandedGerbeEdgeOfCartesianSquare,
  ``overcategoryArrow_unbandedGerbeSliceVertex,
  ``exists_gerbeEdge_of_sliceIso,
  ``homMk_unbandedGerbeSquare_eq_sliceFactor_comp_cartesian
]
