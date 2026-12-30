module

import HigherToposTheory.Chapter7.CoveringDimensionEuclidean
import HigherToposTheory.Chapter7.CoveringDimensionUnions
import HigherToposTheory.Chapter7.ManifoldSheaves

open HigherToposTheory

example : List Lean.Name := [
  ``exists_isOpen_extension_of_subspace,
  ``HasCoveringDimLE.exists_isOpen_refinement_of_subspace,
  ``HasCoverOrderLE.union,
  ``HasCoveringDimLE.union,
  ``hasCoveringDimLE_iUnion_fin,
  ``HasSphereExtensionProperty.of_countable_isClosed,
  ``HasCoveringDimLE.of_countable_isClosed,
  ``HasCoveringDimLE.of_forall_exists_mem_nhds,
  ``zeroDimensionalSpace_of_forall_irrational,
  ``hasCoveringDimLE_of_isEmbedding,
  ``hasCoveringDimLE_finrank,
  ``isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_forall_isEmbedding,
  ``hasCoveringDimLE_of_forall_isEmbedding,
  ``exists_opens_isEmbedding_of_modelWithCorners,
  ``isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_modelWithCorners,
  ``hypercompletion_sheavesOfSpace_eq_top_of_modelWithCorners,
  ``hasEnoughPoints_sheavesOfSpace_of_modelWithCorners,
  ``hasCoveringDimLE_of_modelWithCorners]
