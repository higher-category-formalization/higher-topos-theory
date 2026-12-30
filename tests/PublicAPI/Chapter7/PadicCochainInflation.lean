module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicCochainInflation
example : List Lean.Name :=
  [``WielandProfiniteSite.discreteZModGroupTopology,
    ``WielandProfiniteSite.discreteZModGroup,
    ``WielandProfiniteSite.padicReductionContinuousHom,
    ``WielandProfiniteSite.finiteInflationInclusion,
    ``WielandProfiniteSite.finiteInflationCochains,
    ``WielandProfiniteSite.finiteTupleCochain,
    ``WielandProfiniteSite.finiteTupleCochain_action,
    ``WielandProfiniteSite.finiteTupleInvariant,
    ``WielandProfiniteSite.evalResolutionInflation,
    ``WielandProfiniteSite.inflationResolution_injective,
    ``WielandProfiniteSite.finiteInflationCochains_injective,
    ``WielandProfiniteSite.exists_finiteInflation_cochain,
    ``WielandProfiniteSite.exists_finiteInflation_closed]
