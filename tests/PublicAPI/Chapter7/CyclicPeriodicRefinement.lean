module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CyclicPeriodicRefinement
example : List Lean.Name :=
  [``CyclicPeriodicRefinement.sum_along_surjective,
    ``CyclicPeriodicRefinement.norm_restrict_eq,
    ``CyclicPeriodicRefinement.regularQuotient,
    ``CyclicPeriodicRefinement.regularQuotient_single,
    ``CyclicPeriodicRefinement.regularQuotient_norm,
    ``CyclicPeriodicRefinement.regularQuotient_sub,
    ``CyclicPeriodicRefinement.generator_image_of_surjective,
    ``CyclicPeriodicRefinement.periodicQuotientMap,
    ``CyclicPeriodicRefinement.periodicQuotientMap_f,
    ``CyclicPeriodicRefinement.periodicQuotientMap_augmentation]
