module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.boundaryOpIso,
  ``HigherToposTheory.twoPointsOpIso,
  ``HigherToposTheory.twoPointsJoinToSphere,
  ``HigherToposTheory.weakEquivalence_twoPointsJoinToSphere,
  ``HigherToposTheory.IsGapConnective,
  ``HigherToposTheory.IsGapConnective.mono,
  ``HigherToposTheory.isGapConnective_of_edge_eq,
  ``HigherToposTheory.isGapConnective_of_commSq,
  ``HigherToposTheory.isNConnective_of_isGapConnective_strict_triangle,
  ``HigherToposTheory.ConnectivityAmbient.isGapConnective_of_isNConnective_succ,
  ``HigherToposTheory.ConnectivityAmbient.isNConnective_source_of_isGapConnective,
  ``HigherToposTheory.isCartesianEdge_left_of_isPullbackSquare_arrow,
  ``HigherToposTheory.ConnectivityAmbient.isGapConnective_left_of_isPullbackSquare,
  ``HigherToposTheory.isNConnective_of_isGapConnective_transpose,
  ``HigherToposTheory.ConnectivityAmbient.isGapConnective_and_isNConnective_sphereCotensor,
  ``HigherToposTheory.ConnectivityAmbient.isNConnective_leibnizCotensor_gapMap]
