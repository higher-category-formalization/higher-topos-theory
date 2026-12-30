module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicExactCoinduction
example : List Lean.Name :=
  [``WielandProfiniteSite.discreteTopology_continuousMap_of_compact,
    ``WielandProfiniteSite.discreteIntegralCoind_property,
    ``WielandProfiniteSite.discreteIntegralCoind₁,
    ``WielandProfiniteSite.discreteIntegralCoind₁_map_apply,
    ``WielandProfiniteSite.discreteIntegralCoindInvariantEvaluation,
    ``WielandProfiniteSite.discreteIntegralCoindInvariantEvaluation_apply,
    ``WielandProfiniteSite.discreteIntegralCoind₁_additive,
    ``WielandProfiniteSite.discreteIntegralUnderlyingAbelian_additive,
    ``WielandProfiniteSite.discreteIntegralCoindInvariantIso,
    ``WielandProfiniteSite.discreteIntegralCoind₁_underlying_shortExact,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_additive,
    ``WielandProfiniteSite.abelianSheafToDiscreteIntegralRep_additive,
    ``WielandProfiniteSite.abelianStalkCoindUnderlying_map_shortExact]
