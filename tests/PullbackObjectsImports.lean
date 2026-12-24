module

import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks

/-!
The module on finite limits from pullbacks gives its public names and those of the module on
pullback objects.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject,
    ``IsStableUnderFiniteLimits.prop_of_isFinal, ``IsPullbackObject, ``IsPullbackObject.symm,
    ``IsPullbackObject.isIso_comp, ``IsPullbackObject.comp_isIso, ``IsPullbackObject.nonempty_iso,
    ``exists_isPullbackObject, ``IsPullbackSquare.exists_paste,
    ``IsStableUnderFiniteLimits.prop_of_isPullbackObject]
