module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name := [
  ``unbandedGerbeSliceVertex,
  ``isGerbe_unbandedGerbeSliceVertex,
  ``GerbeBandDescentData,
  ``GerbeBandDescentData.band,
  ``GerbeBandDescentData.piData,
  ``gerbeBandDescentData,
  ``relativeBandOfGerbe,
  ``relativeBandOfGerbe_base
]
