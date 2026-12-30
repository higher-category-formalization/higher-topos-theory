module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicFiniteCochains
example : List Lean.Name :=
  [``WielandProfiniteSite.reduceTuple,
    ``WielandProfiniteSite.reduceTuple_surjective,
    ``WielandProfiniteSite.reduction_eq_of_le,
    ``WielandProfiniteSite.continuous_padicReduction,
    ``WielandProfiniteSite.continuous_reduceTuple,
    ``WielandProfiniteSite.exists_level_const_on_fibers,
    ``WielandProfiniteSite.factorAtLevel,
    ``WielandProfiniteSite.continuous_iff_factorsThroughReduction,
    ``WielandProfiniteSite.exists_common_level_fixed,
    ``WielandProfiniteSite.exists_factorization_fixed_values]
