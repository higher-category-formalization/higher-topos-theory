module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.ConnectivityAmbient.exists_loopObject,
  ``HigherToposTheory.ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isPullbackSquare,
  ``HigherToposTheory.isPullbackSquare_cechSquare,
  ``HigherToposTheory.IsCechNerveOf.exists_isSquareWithSides_cechSquare,
  ``HigherToposTheory.IsCechNerveOf.exists_isSquareWithSides_cechSquare_zero,
  ``HigherToposTheory.ConnectivityAmbient.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf,
  ``HigherToposTheory.IsInfinityTopos.isEilenbergMacLaneObject_succ_iff_of_isCechNerveOf]
