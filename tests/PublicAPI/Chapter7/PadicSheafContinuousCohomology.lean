module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicSheafContinuousCohomology
example : List Lean.Name :=
  [``WielandProfiniteSite.continuousCocycles₀Iso_val,
    ``WielandProfiniteSite.continuousZeroIso_π_val,
    ``WielandProfiniteSite.continuousZeroIso_natural,
    ``WielandProfiniteSite.abelianStalkCochains,
    ``WielandProfiniteSite.abelianStalkCochainCohomology,
    ``WielandProfiniteSite.wielandSheafH0CochainEquiv,
    ``WielandProfiniteSite.wielandSheafH0CochainEquiv_natural,
    ``WielandProfiniteSite.wielandSheafConnecting,
    ``WielandProfiniteSite.abelianStalkCochainConnecting,
    ``WielandProfiniteSite.wielandSheafH_succ_subsingleton_injective,
    ``WielandProfiniteSite.abelianStalkCochainCohomology_succ_isZero_injective,
    ``WielandProfiniteSite.wielandSheafConnecting_surjective,
    ``WielandProfiniteSite.abelianStalkCochainConnecting_surjective,
    ``WielandProfiniteSite.wielandSheafConnectingSuccEquiv,
    ``WielandProfiniteSite.abelianStalkCochainConnectingSuccEquiv,
    ``WielandProfiniteSite.wielandSheafConnecting₀_ker_eq,
    ``WielandProfiniteSite.wielandSheafH1CochainEquivOfShortExact,
    ``WielandProfiniteSite.wielandInjectivePresentationSequence,
    ``WielandProfiniteSite.wielandInjectivePresentationSequence_shortExact,
    ``WielandProfiniteSite.wielandSheafCochainCohomologyEquiv,
    ``WielandProfiniteSite.wielandSheafContinuousCohomologyEquiv,
    ``WielandProfiniteSite.discreteIntegralSheafContinuousCohomologyEquiv]
