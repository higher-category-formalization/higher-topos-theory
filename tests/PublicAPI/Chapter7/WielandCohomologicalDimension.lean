module

import HigherToposTheory

open WielandCohomologicalDimension

example : List Lean.Name :=
  [``wielandInfinitySheaves_eq_siteSheafTopos,
    ``isInfinityTopos_wielandInfinitySheaves,
    ``wielandInfinitySheavesCohomologyIsoContinuous,
    ``wielandInfinitySheavesCohomologyEquiv,
    ``hasAbelianCohomologicalDimensionLE_two_wielandInfinitySheaves,
    ``not_hasAbelianCohomologicalDimensionLE_one_wielandInfinitySheaves,
    ``hasCohomologicalDimensionLE_two_wielandInfinitySheaves,
    ``not_hasCohomologicalDimensionLE_one_wielandInfinitySheaves,
    ``hasEilenbergMacLaneCohomologicalDimLE_two_and_not_one_wielandInfinitySheaves,
    ``exists_isFinal_exact_cohomologicalDimension_two_wielandInfinitySheaves,
    ``unconditional_warning_7_2_2_31_topos_clauses]
