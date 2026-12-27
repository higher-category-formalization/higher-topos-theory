module

import HigherToposTheory

open HigherToposTheory.InternalLeftFibration

example : List Lean.Name := [
  ``comparisonSquare_pointSliceMap,
  ``hasPullbackComparisons_of_isPullbackSquare,
  ``hasPullbackComparisons_pointSliceMap_iff,
  ``range_le_diagrams_of_vertices,
  ``isPullbackSquare_comparisonSquare_identity,
  ``isFullyFaithful_map_overSimplicialObject,
  ``comparisonSquareFamily_vertex,
  ``isStableUnderFiniteLimits_hasPullbackComparisons,
  ``isLeftExact_map_overSimplicialObject
]
