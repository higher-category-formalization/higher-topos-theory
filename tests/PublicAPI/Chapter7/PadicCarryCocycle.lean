module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicCarryCocycle
example : List Lean.Name :=
  [``WielandProfiniteSite.residue,
    ``WielandProfiniteSite.residue_zero,
    ``WielandProfiniteSite.residue_one,
    ``WielandProfiniteSite.residue_add,
    ``WielandProfiniteSite.continuous_residue,
    ``WielandProfiniteSite.carry,
    ``WielandProfiniteSite.mul_carry,
    ``WielandProfiniteSite.continuous_carry,
    ``WielandProfiniteSite.carryCochain,
    ``WielandProfiniteSite.carry_zero_left,
    ``WielandProfiniteSite.carry_zero_right,
    ``WielandProfiniteSite.carry_cocycle,
    ``WielandProfiniteSite.addHom_int_eq_zero_of_compact,
    ``WielandProfiniteSite.carry_not_coboundary]
