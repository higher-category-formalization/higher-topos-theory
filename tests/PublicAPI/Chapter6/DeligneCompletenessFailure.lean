module

import HigherToposTheory

-- DeligneCompletenessFailure (HTT Remark 6.5.4.7)
example : List Lean.Name :=
  [ ``HigherToposTheory.DeligneCompletenessFailure.isFinal_spaces_RTop,
    ``HigherToposTheory.DeligneCompletenessFailure.isHFinal_spaces_RTop,
    ``HigherToposTheory.DeligneCompletenessFailure.RTopPoint,
    ``HigherToposTheory.DeligneCompletenessFailure.rTopPointOfInfinityToposPoint,
    ``HigherToposTheory.DeligneCompletenessFailure.rTopPointOfInfinityToposPoint_edge_val,
    ``HigherToposTheory.DeligneCompletenessFailure.rTopPointOfInfinityToposPoint_surjective,
    ``HigherToposTheory.DeligneCompletenessFailure.isIso_map_inverseImage_iff_of_areHomotopic,
    ``HigherToposTheory.DeligneCompletenessFailure.isIso_map_inverseImage_iff_of_homMk_rTopPoint_eq,
    ``HigherToposTheory.DeligneCompletenessFailure.hasEnoughPoints_iff_forall_rTopPoint,
    ``HigherToposTheory.DeligneCompletenessFailure.hasEnoughPoints_iff_forall_rTopPoint_exists,
    ``HigherToposTheory.DeligneCompletenessFailure.hasEnoughPoints_iff_of_isFinal_RTop,
    ``HigherToposTheory.DeligneCompletenessFailure.hasEnoughPoints_iff_of_categoricalEquivalence,
    ``HigherToposTheory.DeligneCompletenessFailure.hasEnoughPoints_spaces,
    ``HigherToposTheory.DeligneCompletenessFailure.isNConnective_top_map_inverseImage,
    ``HigherToposTheory.DeligneCompletenessFailure.hypercompletion_eq_top_of_hasEnoughPoints,
    ``HigherToposTheory.DeligneCompletenessFailure.exists_stalkwiseIso_not_isIso_sheavesOfSpace_sequences,
    ``HigherToposTheory.DeligneCompletenessFailure.coherentSpace_sheafTopos_not_always_hasEnoughPoints,
    ``HigherToposTheory.DeligneCompletenessFailure.remark_6_5_4_7 ]
