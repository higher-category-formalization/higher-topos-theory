module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- DiscreteCohomologyNaturality
example : List Lean.Name :=
  [``DiscreteGroupContinuousCohomology.ordinaryIntertwiner,
    ``DiscreteGroupContinuousCohomology.resolutionEval_map,
    ``DiscreteGroupContinuousCohomology.partialProd_map,
    ``DiscreteGroupContinuousCohomology.inhomogeneousCochainEquiv_map,
    ``DiscreteGroupContinuousCohomology.continuousOrdinaryCochainsIso_natural,
    ``DiscreteGroupContinuousCohomology.continuousOrdinaryCohomologyIso_natural]
