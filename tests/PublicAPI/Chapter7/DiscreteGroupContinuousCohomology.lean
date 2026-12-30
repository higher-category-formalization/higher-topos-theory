module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- DiscreteGroupContinuousCohomology
example : List Lean.Name :=
  [``DiscreteGroupContinuousCohomology.resolutionEval,
    ``DiscreteGroupContinuousCohomology.resolutionCurry,
    ``DiscreteGroupContinuousCohomology.resolutionEval_injective,
    ``DiscreteGroupContinuousCohomology.resolutionEval_curry,
    ``DiscreteGroupContinuousCohomology.resolutionTupleEquiv,
    ``DiscreteGroupContinuousCohomology.resolutionEval_action,
    ``DiscreteGroupContinuousCohomology.resolutionEval_d,
    ``DiscreteGroupContinuousCohomology.homogeneousEval_translate,
    ``DiscreteGroupContinuousCohomology.homogeneousCochainOfFunction,
    ``DiscreteGroupContinuousCohomology.inhomogeneousCochainEquiv,
    ``DiscreteGroupContinuousCohomology.ordinaryRep,
    ``DiscreteGroupContinuousCohomology.inhomogeneousCochainEquiv_d,
    ``DiscreteGroupContinuousCohomology.underlyingHomogeneousCochains,
    ``DiscreteGroupContinuousCohomology.continuousOrdinaryCochainsIso,
    ``DiscreteGroupContinuousCohomology.continuousOrdinaryCohomologyIso]
