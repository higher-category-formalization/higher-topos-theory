module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- WielandNaturalCohomology
example : List Lean.Name :=
  [``WielandProfiniteSite.wielandSheafH0CochainNatIso,
    ``WielandProfiniteSite.discreteHomogeneousCochainsForget_additive,
    ``WielandProfiniteSite.wielandStalkCochainDeltaFunctor,
    ``WielandProfiniteSite.wielandStalkCochainDeltaFunctor_vanishesOnInjectives,
    ``WielandProfiniteSite.wielandStalkCochainDeltaFunctor_isUniversal,
    ``WielandProfiniteSite.wielandSheafStalkDeltaFunctorIso,
    ``WielandProfiniteSite.wielandSheafStalkDeltaFunctorIso_zero,
    ``WielandProfiniteSite.discreteIntegralContinuousCohomologyFunctor,
    ``WielandProfiniteSite.wielandStalkContinuousCohomologyFunctor,
    ``WielandProfiniteSite.wielandStalkContinuousCochainNatIso,
    ``WielandProfiniteSite.wielandSheafContinuousCohomologyNatIso,
    ``WielandProfiniteSite.wielandStalkContinuousConnecting,
    ``WielandProfiniteSite.wielandSheafContinuousCohomologyNatIso_comm_δ]
