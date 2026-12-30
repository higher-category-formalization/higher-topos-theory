module

import HigherToposTheory.Chapter7.CoefficientSheafIntersection

/-!
Import and cross-module visibility regression check for
`HigherToposTheory.Chapter7.CoefficientSheafIntersection` (Hub `#4072`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory

namespace HigherToposTheory.CoefficientSheafIntersectionImportsTest

def exportedDeclarations : List Lean.Name :=
  [``CoefficientSheafIntersection.PreservesCoveringSieveLimits,
    ``CoefficientSheafIntersection.preservesCoveringSieveLimits_of_rightAdjoint,
    ``CoefficientSheafIntersection.AdmitsCoveringSieveLimits,
    ``CoefficientSheafIntersection.admitsCoveringSieveLimits_ihom,
    ``CoefficientSheafIntersection.isSheaf_of_comp_fullyFaithful,
    ``CoefficientSheafIntersection.isSheaf_comp_of_preservesDiagram,
    ``CoefficientSheafIntersection.isSheaf_comp_iff_of_preservesDiagram,
    ``CoefficientSheafIntersection.isSheaf_comp_iff,
    ``CoefficientSheafIntersection.isSheaf_fullSubcategory_ι_iff,
    ``CoefficientSheafIntersection.isSheaf_fullSubcategory_ι_iff_of_rightAdjoint,
    ``CoefficientSheafIntersection.isSheaf_functor_of_pointwise,
    ``CoefficientSheafIntersection.isSheaf_functor_iff_of_exists_limits,
    ``CoefficientSheafIntersection.isSheaf_functor_iff,
    ``CoefficientSheafIntersection.isSheaf_fullSubcategory_functor_iff,
    ``CoefficientSheafIntersection.mono_ihom_map,
    ``CoefficientSheafIntersection.mono_sheavesOfSpace_ι_comp_ihom_map,
    ``CoefficientSheafIntersection.coefficientDiagramObjects,
    ``CoefficientSheafIntersection.coefficientDiagrams,
    ``CoefficientSheafIntersection.mem_coefficientDiagrams_vertex,
    ``CoefficientSheafIntersection.mem_coefficientDiagrams_vertex_iff_range_le,
    ``CoefficientSheafIntersection.range_ihom_map_fullSubcategory_ι_eq,
    ``CoefficientSheafIntersection.range_sheavesOfSpace_comp_ihom_map_eq_inf,
    ``CoefficientSheafIntersection.range_sheavesOfSpace_comp_ihom_map_eq_coefficientDiagrams_inf,
    ``CoefficientSheafIntersection.range_sheavesOfSpace_comp_ihom_map_eq_inf_of_rightAdjoint,
    ``CoefficientSheafIntersection.sheavesOfSpaceToRangeIso,
    ``CoefficientSheafIntersection.sheavesOfSpaceToRangeIso_hom_ι,
    ``CoefficientSheafIntersection.sheavesOfSpaceIsoIntersection,
    ``CoefficientSheafIntersection.sheavesOfSpaceIsoIntersection_hom_ι,
    ``CoefficientSheafIntersection.sheavesOfSpaceIsoIntersection_inv_comp,
    ``CoefficientSheafIntersection.swapTensor,
    ``CoefficientSheafIntersection.swapTensor_eq_associator_braiding,
    ``CoefficientSheafIntersection.swapTensor_swapTensor,
    ``CoefficientSheafIntersection.functorSwapHom,
    ``CoefficientSheafIntersection.uncurry_uncurry_comp_functorSwapHom,
    ``CoefficientSheafIntersection.functorSwapHom_comp_functorSwapHom,
    ``CoefficientSheafIntersection.functorSwapIso,
    ``CoefficientSheafIntersection.functorSwapIso_symm,
    ``CoefficientSheafIntersection.functorSwapIso_hom_evalAtVertex,
    ``CoefficientSheafIntersection.functorSwapIso_inv_evalAtVertex,
    ``CoefficientSheafIntersection.functorSwapIso_hom_double_evalAtVertex,
    ``CoefficientSheafIntersection.functorSwapIso_hom_vertex_eval,
    ``CoefficientSheafIntersection.sheafUncurryHom,
    ``CoefficientSheafIntersection.sheafUncurryHom_ι,
    ``CoefficientSheafIntersection.sheafCurryHom,
    ``CoefficientSheafIntersection.sheafCurryHom_comp_ihom_map_ι,
    ``CoefficientSheafIntersection.sheafCurryingIso,
    ``CoefficientSheafIntersection.sheafCurryingIso_hom_comp_ihom_map_ι,
    ``CoefficientSheafIntersection.sheafCurryingIso_inv_comp_ι,
    ``CoefficientSheafIntersection.range_sheavesOfSpace_comp_functorSwapIso_eq,
    ``CoefficientSheafIntersection.sheafCurryingIso_hom_evalAtVertex_ι,
    ``CoefficientSheafIntersection.sheafCurryingIso_hom_evalAtVertex_sheafEvaluation,
    ``CoefficientSheafIntersection.sheafCurryingIso_inv_sheafEvaluation,
    ``CoefficientSheafIntersection.sheafCurryingIso_hom_ihom_map_sheafEvaluation,
    ``CoefficientSheafIntersection.sheafCurryingIso_inv_sheafEvaluation_evalAtVertex,
    ``CoefficientSheafIntersection.small_opens_of_small,
    ``CoefficientSheafIntersection.small_nerve_posetSubBelow_of_small_opens,
    ``CoefficientSheafIntersection.small_nerve_posetSubBelow_of_small,
    ``CoefficientSheafIntersection.admitsCoveringSieveLimits_spaces,
    ``CoefficientSheafIntersection.admitsCoveringSieveLimits_spaces_of_small,
    ``CoefficientSheafIntersection.isSheaf_presheaves_iff,
    ``CoefficientSheafIntersection.presheafSheafCurryingIso,
    ``CoefficientSheafIntersection.presheafSheafCurryingIso_hom_comp_ihom_map_ι,
    ``CoefficientSheafIntersection.presheafSheafCurryingIso_hom_evalAtVertex_sheafEvaluation,
    ``CoefficientSheafIntersection.isSheaf_reflectivePresheafSubcategory_iff,
    ``CoefficientSheafIntersection.range_reflectivePresheafSheaves_eq_inf,
    ``CoefficientSheafIntersection.reflectivePresheafSheavesIsoIntersection,
    ``CoefficientSheafIntersection.presheafNerveSheafCurryingIso]

theorem swapTensor_def (K D Z : SSet.{0}) :
    CoefficientSheafIntersection.swapTensor K D Z =
      lift (snd K (D ⊗ Z) ≫ fst D Z) (lift (fst K (D ⊗ Z)) (snd K (D ⊗ Z) ≫ snd D Z)) :=
  rfl

end HigherToposTheory.CoefficientSheafIntersectionImportsTest
