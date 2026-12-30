module

import HigherToposTheory.Chapter3.LeftConeCartesianRestriction

open HigherToposTheory HigherToposTheory.MarkedSSet

example : List Lean.Name :=
  [``leftFibrations_finalEndpoint,
    ``stdSimplex_app_apply,
    ``apply_ne_zero_of_comp_eq_const,
    ``range_le_horn_of_comp_eq_const,
    ``eq_const_one_of_yonedaEquiv_zero,
    ``flat_marked_of_comp_mono,
    ``isIso_pullback_fst_of_factor,
    ``baseChangeTotal_mem_of_factor,
    ``isIso_baseChangeTotal_of_factor,
    ``overTest_markedAnodyne_of_isPullback_final,
    ``markedAnodyne_baseChangeTotal_leftConeBase,
    ``exists_markedAnodyne_to_natural,
    ``pullbackNaturalIso,
    ``isCartesianFibrant_pullback_natural,
    ``absoluteCartesianEquivalences_pullback_fst_natural_iff,
    ``leftCone_vertex_cases,
    ``markedAnodyne_pullback_map_leftConeBase,
    ``isCartesianFibration_leftConeRestriction,
    ``leftConeRestrictionInclusion,
    ``isIso_pullback_map_leftConeRestrictionInclusion,
    ``isCartesianEquivalence_leftConeRestrictionInclusion_iff]
