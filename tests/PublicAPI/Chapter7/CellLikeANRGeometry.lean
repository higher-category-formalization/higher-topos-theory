module

import HigherToposTheory

/-!
# Public API checks for `HigherToposTheory.Chapter7.CellLikeANRGeometry`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.CellLikeANRGeometry.exists_extension_of_isClosed_compact
  , ``HigherToposTheory.CellLikeANRGeometry.exists_open_nhds_nullHomotopic
  , ``HigherToposTheory.CellLikeANRGeometry.locallyPathConnectedSpace_of_anr
  , ``HigherToposTheory.CellLikeANRGeometry.locallyConnectedSpace_of_anr
  , ``HigherToposTheory.CellLikeANRGeometry.sigmaCompactSpace_of_connected_locallyCompact_metrizable
  , ``HigherToposTheory.CellLikeANRGeometry.secondCountableTopology_of_connected_locallyCompact_metrizable
  , ``HigherToposTheory.CellLikeANRGeometry.separableSpace_of_connected_locallyCompact_metrizable
  , ``HigherToposTheory.CellLikeANRGeometry.sigmaCompactSpace_of_isProperMap
  , ``HigherToposTheory.CellLikeANRGeometry.separableSpace_of_isProperMap_sigmaCompact
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_retract_isOpen_tietzeExtension
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_homeomorph
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_isClopen
  , ``HigherToposTheory.CellLikeANRGeometry.exists_continuous_injective_hilbertCube
  , ``HigherToposTheory.CellLikeANRGeometry.exists_isClosedEmbedding_hilbertCube
  , ``HigherToposTheory.CellLikeANRGeometry.exists_isClosedEmbedding_hilbertCubeProdReal
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_clopen_partition
  , ``HigherToposTheory.CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_isOpen ]
