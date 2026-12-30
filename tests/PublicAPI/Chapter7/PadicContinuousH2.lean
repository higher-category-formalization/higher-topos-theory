module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicContinuousH2
example : List Lean.Name :=
  [``WielandProfiniteSite.integralTrivialRep,
    ``WielandProfiniteSite.homogeneousCarryMap,
    ``WielandProfiniteSite.homogeneousCarryMap_apply,
    ``WielandProfiniteSite.homogeneousCarry,
    ``WielandProfiniteSite.degreeOneHomogeneousDifferential_apply,
    ``WielandProfiniteSite.degreeTwoHomogeneousDifferential_apply,
    ``WielandProfiniteSite.homogeneousCarry_closed,
    ``WielandProfiniteSite.degreeTwoCyclesIso,
    ``WielandProfiniteSite.carryCycle,
    ``WielandProfiniteSite.carryCycle_iCycles,
    ``WielandProfiniteSite.carryClass,
    ``WielandProfiniteSite.degreeOneHomogeneousCochain_shift,
    ``WielandProfiniteSite.homogeneousCarry_not_boundary,
    ``WielandProfiniteSite.carryClass_ne_zero,
    ``WielandProfiniteSite.nontrivial_continuousH2]
