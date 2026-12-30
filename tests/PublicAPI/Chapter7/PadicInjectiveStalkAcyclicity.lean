module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicInjectiveStalkAcyclicity
example : List Lean.Name :=
  [``WielandProfiniteSite.groupCohomology_succ_subsingleton_injective,
    ``WielandProfiniteSite.stalk_continuousCohomology_succ_subsingleton]
