module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CyclicPeriodicInflation
example : List Lean.Name :=
  [``CyclicPeriodicInflation.periodicPullback_eval,
    ``CyclicPeriodicInflation.periodicModuleMap,
    ``CyclicPeriodicInflation.periodicModuleMap_f_apply,
    ``CyclicPeriodicInflation.periodicModuleHomologyIso,
    ``CyclicPeriodicInflation.periodicModuleHomologyIso_natural,
    ``CyclicPeriodicInflation.homologyMap_eq_zero_of_cycles,
    ``CyclicPeriodicInflation.periodicModule_d_succ,
    ``CyclicPeriodicInflation.norm_eq_card_nsmul,
    ``CyclicPeriodicInflation.card_nsmul_mem_range_of_norm_eq_zero,
    ``CyclicPeriodicInflation.periodicModuleMap_homology_even_eq_zero,
    ``CyclicPeriodicInflation.periodicModuleMap_homology_odd_eq_zero,
    ``CyclicPeriodicInflation.groupCohomology_map_even_eq_zero,
    ``CyclicPeriodicInflation.groupCohomology_map_odd_eq_zero]
