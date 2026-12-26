module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name :=
  [``basedPeriodLoops,
   ``constantPeriodLoop,
   ``basedPeriodRestriction,
   ``basedPeriodRestriction_constant,
   ``basedPeriodRestriction_refl,
   ``basedPeriodRestriction_comp,
   ``basedPeriodRestriction_eventually_homotopic_const,
   ``basedPeriodRestriction_eventually_one,
   ``basedPeriodRestriction_eventually_constant_component]
