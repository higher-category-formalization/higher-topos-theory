module

import HigherToposTheory

-- Step (2) of the proof of HTT Corollary A.3.6.18: homotopy limit cones are stable under
-- `κ`-filtered colimits, and limits commute with `κ`-filtered colimits
example : List Lean.Name :=
  [``HigherToposTheory.preservesColimitsOfShape_lim_of_isCardinalFiltered,
    ``HigherToposTheory.isStableUnderColimitsOfShape_of_arrow,
    ``HigherToposTheory.exists_isHomotopyLimit_stable_cardinalFiltered]
