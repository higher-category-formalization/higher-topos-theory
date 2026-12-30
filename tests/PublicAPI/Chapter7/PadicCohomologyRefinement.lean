module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicCohomologyRefinement
example : List Lean.Name :=
  [``WielandProfiniteSite.finiteLevelReductionHom,
    ``WielandProfiniteSite.finiteLevelReductionHom_apply,
    ``WielandProfiniteSite.finiteLevelReductionContinuousHom,
    ``WielandProfiniteSite.kernelFixedSubmodule_mono,
    ``WielandProfiniteSite.finiteRefinementInclusion,
    ``WielandProfiniteSite.finiteRefinementCochains,
    ``WielandProfiniteSite.finiteRefinementCochains_comp_inflation,
    ``WielandProfiniteSite.finiteRefinementCochains_refl,
    ``WielandProfiniteSite.finiteRefinementCochains_comp,
    ``WielandProfiniteSite.finiteRefinementClassMap,
    ``WielandProfiniteSite.finiteInflationClassMap,
    ``WielandProfiniteSite.finiteRefinementClassMap_comp_inflation,
    ``WielandProfiniteSite.finiteRefinementClassMap_refl,
    ``WielandProfiniteSite.finiteRefinementClassMap_comp,
    ``WielandProfiniteSite.topModuleHomologyπ_surjective,
    ``WielandProfiniteSite.exists_finiteInflation_cycle,
    ``WielandProfiniteSite.exists_finiteInflation_class,
    ``WielandProfiniteSite.exists_refinement_zero_of_inflation_zero,
    ``WielandProfiniteSite.finiteInflationClassMap_eq_iff_exists_refinement,
    ``WielandProfiniteSite.finiteCohomologyDiagram,
    ``WielandProfiniteSite.finiteCohomologyCocone,
    ``WielandProfiniteSite.isColimit_finiteCohomologyUnderlying,
    ``WielandProfiniteSite.isColimit_finiteCohomologyModules]
