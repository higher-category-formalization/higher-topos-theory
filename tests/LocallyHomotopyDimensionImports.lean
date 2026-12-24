module

import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter7.YonedaPathComponents

open HigherToposTheory

example : List Lean.Name := [
  ``LeftFibrationCovariantZigzag.exists_isInitial_iff,
  ``spacesπ₀CorepresentableBy,
  ``nonempty_corepresentableBy_spacesπ₀_of_zigzag,
  ``nonempty_corepresentableBy_printedYonedaVertex,
  ``IsLocallyOfHomotopyDimensionLE,
  ``hasHomotopyDimensionLE_iff_of_isFinal,
  ``hasHomotopyDimensionLE_slice_of_forall_section,
  ``hasHomotopyDimensionLE_zero_slice_of_forall_section,
  ``exists_comp_eq_of_corepresentableBy,
  ``exists_comp_eq_of_isEffectiveEpimorphism_presheaves,
  ``hasHomotopyDimensionLE_zero_slice_printedYonedaVertex,
  ``isLocallyOfHomotopyDimensionLE_zero_presheaves]
