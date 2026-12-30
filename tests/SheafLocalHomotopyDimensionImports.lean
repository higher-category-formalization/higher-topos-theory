module

import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter7.PosetRestrictionAdjoint
import HigherToposTheory.Chapter7.SheafGenerators
import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension
import HigherToposTheory.Chapter7.SheafSectionsCoveringDimension

open HigherToposTheory

example : List Lean.Name := [
  ``IsStableUnderSmallColimits.inverseImage,
  ``GeneratesUnderSmallColimits.image_leftAdjoint,
  ``exists_leftAdjoint_pre_nerveMap,
  ``exists_leftAdjoint_latticeSheafObjects_ι,
  ``exists_generators_of_leftAdjoint_ι,
  ``exists_generators_sheavesOfSpace,
  ``nonempty_obj_of_local_boundary_fillers_le,
  ``nonempty_sheafSections_of_local_boundary_fillers_le,
  ``IsNConnective.surjective_mapπ₀_of_hasCoveringDimLE,
  ``IsNConnective.surjective_mapπ₀_of_forall_le,
  ``isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis,
  ``isLocallyOfHomotopyDimensionLE_of_isBasis_hasCoveringDimLE,
  ``HasCoveringDimLE.isLocallyOfHomotopyDimensionLE_sheavesOfSpace,
  ``isLocallyOfHomotopyDimensionLE_of_forall_metrizableSpace,
  ``IsSheaf.isLimitDiagram_posetCone_smallest,
  ``isLocallyOfHomotopyDimensionLE_zero_of_forall_finite]
