module

import HigherToposTheory

open HigherToposTheory

-- Raw Joyal relative homotopies give the minimal-model relation
example : List Lean.Name := [
  ``RelativeJoyalHomotopyMinimality.exists_coherentHomotopy_relative_over_of_rlp,
  ``RelativeJoyalHomotopyMinimality.exists_coherentRel_of_relativeLeftHomotopy,
  ``RelativeJoyalHomotopyMinimality.isHomotopicRelOver_of_coherentRelativeFamily,
  ``RelativeJoyalHomotopyMinimality.isHomotopicRelOver_of_relativeLeftHomotopy,
  ``RelativeJoyalHomotopyMinimality.isHomotopicRelBoundary_of_relativeLeftHomotopy,
  ``RelativeJoyalHomotopyMinimality.eq_of_relativeLeftHomotopy_of_range_le_minimalModel]
