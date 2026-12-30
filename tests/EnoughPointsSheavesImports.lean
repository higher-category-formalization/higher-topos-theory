module

import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.FrameSheafTopos
import HigherToposTheory.Chapter7.ImageFactorization
import HigherToposTheory.Chapter7.ReflectiveTopos

open HigherToposTheory

example : List Lean.Name := [
  ``isInfinityTopos_of_reflection,
  ``isInfinityTopos_latticeSheafObjects,
  ``isInfinityTopos_sheavesOfSpace,
  ``isInfinityTopos_spaces,
  ``IsInfinityTopos.exists_image,
  ``InfinityToposPoint,
  ``HasEnoughPoints,
  ``HasEnoughPoints.hypercompletion_eq_top,
  ``IsNConnective.isIso_map_inverseImage,
  ``isNConnective_top_of_forall_map,
  ``pointOfSpace,
  ``pointOfSpace_pushforward,
  ``isIso_map_pointOfSpace_iff,
  ``isNConnective_top_iff_forall_isIso_map,
  ``isNConnective_top_iff_forall_isStalkEquivalence,
  ``IsLocallyOfHomotopyDimensionLE.isIso_iff_forall_isIso_map,
  ``IsLocallyOfHomotopyDimensionLE.hasEnoughPoints_sheavesOfSpace,
  ``hasEnoughPoints_sheavesOfSpace_iff]
