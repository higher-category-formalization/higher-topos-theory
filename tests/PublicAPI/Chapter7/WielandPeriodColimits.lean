module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name :=
  [``basedPeriodRestriction_val,
   ``periodComponents,
   ``periodHomotopyGroups,
   ``subsingleton_colimit_periodComponents,
   ``subsingleton_colimit_periodHomotopyGroups]
