module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicSheafInvariantResolution
example : List Lean.Name :=
  [``WielandProfiniteSite.wielandLevelZeroIsTerminal,
    ``WielandProfiniteSite.kernelFixedSubmodule_zero_eq_invariants,
    ``WielandProfiniteSite.wielandAbelianGlobalSections,
    ``WielandProfiniteSite.wielandAbelianGlobalSections_additive,
    ``WielandProfiniteSite.underlyingIntegralAbelian,
    ``WielandProfiniteSite.discreteIntegralInvariants,
    ``WielandProfiniteSite.discreteIntegralGlobalSectionsIso,
    ``WielandProfiniteSite.abelianStalkInvariants,
    ``WielandProfiniteSite.globalSectionsAbelianStalkInvariantsIso,
    ``WielandProfiniteSite.abelianStalkInvariants_additive,
    ``WielandProfiniteSite.wielandOrdinaryCoefficient,
    ``WielandProfiniteSite.wielandOrdinaryEvaluation,
    ``WielandProfiniteSite.wielandOrdinaryEvaluation_natural,
    ``WielandProfiniteSite.wielandOrdinaryEvaluationIso,
    ``WielandProfiniteSite.wielandOrdinaryStalkInvariantsIso,
    ``WielandProfiniteSite.wielandSheafCohomologyInvariantResolutionEquiv,
    ``WielandProfiniteSite.wielandSheafCohomologyInvariantResolutionEquiv_natural,
    ``WielandProfiniteSite.wielandSheafH0ContinuousEquiv]
