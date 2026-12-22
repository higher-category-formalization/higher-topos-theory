module

import HigherToposTheory.Chapter7.SliceHomotopyDimensionCW

open HigherToposTheory

example : List Lean.Name := [
  ``hasSimplicialHomotopyInverse_of_isIso_homMk,
  ``isNConnective_spacesEdgeOfHom_iff,
  ``isIso_homMk_spacesEdgeOfHom_of_weakEquivalence,
  ``isNConnective_spacesEdgeOfHom_iff_of_weakEquivalences,
  ``isNConnective_spacesEdgeOfHom_of_hasLiftingProperty,
  ``singularKan,
  ``isNConnective_singularKan_map_of_surjective,
  ``isNConnective_singularKan_map_skeleton,
  ``hasHomotopyDimensionLE_slice_iff_forall_section,
  ``IsHomotopyRetractOfCWComplex,
  ``hasHomotopyDimensionLE_slice_spaces_iff,
  ``IsHomotopyRetractOfCWComplex.congr,
  ``IsHomotopyRetractOfCWComplex.of_homotopyEquiv,
  ``hasHomotopyDimensionLE_slice_spaces_of_homotopyEquiv,
  ``hasHomotopyDimensionLE_slice_spaces_singularKan_toTop,
  ``hasHomotopyDimensionLE_slice_spaces_bot_iff,
  ``IsHomotopyRetractOfCWComplex.contractibleSpace]
