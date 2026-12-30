module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicExactHomogeneousCochains
example : List Lean.Name :=
  [``WielandProfiniteSite.discreteResolutionProperty,
    ``WielandProfiniteSite.discreteResolutionTerm,
    ``WielandProfiniteSite.discreteResolutionTerm_zero,
    ``WielandProfiniteSite.discreteResolutionTerm_succ,
    ``WielandProfiniteSite.discreteResolutionTerm_additive,
    ``WielandProfiniteSite.discreteResolutionTerm_underlying_shortExact,
    ``WielandProfiniteSite.discreteHomogeneousCochains,
    ``WielandProfiniteSite.discreteHomogeneousCochains_eval,
    ``WielandProfiniteSite.discreteHomogeneousCochains_additive,
    ``WielandProfiniteSite.discreteHomogeneousCochainsForget,
    ``WielandProfiniteSite.underlyingDiscreteHomogeneousCochains,
    ``WielandProfiniteSite.underlyingDiscreteHomogeneousCochainsEvalIso,
    ``WielandProfiniteSite.underlyingDiscreteHomogeneousCochains_shortExact,
    ``WielandProfiniteSite.abelianStalkHomogeneousCochains_shortExact,
    ``WielandProfiniteSite.underlyingDiscreteContinuousCohomologyIso,
    ``WielandProfiniteSite.underlyingDiscreteContinuousCohomologyIso_natural]
