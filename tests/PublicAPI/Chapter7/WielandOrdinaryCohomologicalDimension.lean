module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- WielandOrdinaryCohomologicalDimension
example : List Lean.Name :=
  [``WielandProfiniteSite.wielandSheafH_subsingleton_of_three_le,
    ``WielandProfiniteSite.wielandSheaf_nontrivial_H2,
    ``WielandProfiniteSite.wielandOrdinarySheafCohomologicalDimensionTwo]
