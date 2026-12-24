module

import HigherToposTheory.Chapter7.FilteredColimitPullbacks

/-! The module on finite limits of colimit cones gives its public names. -/

open HigherToposTheory

example : List Lean.Name :=
  [``FunctorFilteredColimits.colimitConeObjects,
    ``FunctorFilteredColimits.LeftExactColimit.isStableUnderFiniteLimits_colimitConeObjects]
