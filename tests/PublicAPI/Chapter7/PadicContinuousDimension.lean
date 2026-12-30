module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicContinuousDimension
example : List Lean.Name :=
  [``WielandProfiniteSite.finiteLevelReductionHom_surjective,
    ``WielandProfiniteSite.finiteQuotient_generator,
    ``WielandProfiniteSite.card_finiteQuotient,
    ``WielandProfiniteSite.card_finiteLevelReductionKer,
    ``WielandProfiniteSite.finiteLevelReduction_double_map_eq_zero,
    ``WielandProfiniteSite.ordinaryFiniteClassMap_double_eq_zero,
    ``WielandProfiniteSite.continuousCohomology_subsingleton_of_three_le,
    ``WielandProfiniteSite.continuousIntegralCohomologicalDimensionTwo]
