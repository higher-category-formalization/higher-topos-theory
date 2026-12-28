import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``exists_bounded_connectedAffine_refinement, ``boundedConnectedAffineStage,
    ``boundedConnectedAffineIndex, ``boundedConnectedAffineToBounded,
    ``small_boundedConnectedAffineIndex, ``incoming_bounded_connectedAffine_edge,
    ``boundedConnectedAffineIndex_initial]
