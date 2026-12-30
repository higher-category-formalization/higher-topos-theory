module

import HigherToposTheory

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.NCategoryConditionIndependence
open scoped Simplicial

universe u

-- Root public API pin for HigherToposTheory.Chapter2.NCategoryConditionIndependence
example : List Lean.Name := [
  ``HigherToposTheory.NCategoryConditionIndependence.SimplexLabel,
  ``HigherToposTheory.NCategoryConditionIndependence.SimplexLabel.const,
  ``HigherToposTheory.NCategoryConditionIndependence.SimplexLabel.const_label,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateLabels,
  ``HigherToposTheory.NCategoryConditionIndependence.labelAt,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateLabels_obj_ext,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateLabels_map_label,
  ``HigherToposTheory.NCategoryConditionIndependence.map_mem_degenerate_of_not_mono,
  ``HigherToposTheory.NCategoryConditionIndependence.homOfLabelFn,
  ``HigherToposTheory.NCategoryConditionIndependence.homOfLabelFn_app_label,
  ``HigherToposTheory.NCategoryConditionIndependence.labelFnOfHom,
  ``HigherToposTheory.NCategoryConditionIndependence.labelFnOfHom_eq_of_degenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.labelFnOfHom_homOfLabelFn,
  ``HigherToposTheory.NCategoryConditionIndependence.homOfLabelFn_labelFnOfHom,
  ``HigherToposTheory.NCategoryConditionIndependence.homEquivLabelFn,
  ``HigherToposTheory.NCategoryConditionIndependence.hom_ext_labelFn,
  ``HigherToposTheory.NCategoryConditionIndependence.exists_extension_of_mono,
  ``HigherToposTheory.NCategoryConditionIndependence.hasLiftingProperty_terminal_from_of_mono,
  ``HigherToposTheory.NCategoryConditionIndependence.kanComplex_nondegenerateLabels,
  ``HigherToposTheory.NCategoryConditionIndependence.quasicategory_nondegenerateLabels,
  ``HigherToposTheory.NCategoryConditionIndependence.unique_nondegenerateLabels_of_lt,
  ``HigherToposTheory.NCategoryConditionIndependence.bijective_boundary_ι_comp_nondegenerateLabels,
  ``HigherToposTheory.NCategoryConditionIndependence.simplexOfValue,
  ``HigherToposTheory.NCategoryConditionIndependence.simplexOfValue_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.simplexOfValue_self_eq_const,
  ``HigherToposTheory.NCategoryConditionIndependence.mem_nonDegenerate_nondegenerateLabels_iff,
  ``HigherToposTheory.NCategoryConditionIndependence.boundary_comp_eq_of_nondegenerateLabels,
  ``HigherToposTheory.NCategoryConditionIndependence.triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.hasLiftingProperty_terminal_from_triangleLabeling_of_mono,
  ``HigherToposTheory.NCategoryConditionIndependence.kanComplex_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.quasicategory_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.unique_triangleLabeling_zero,
  ``HigherToposTheory.NCategoryConditionIndependence.unique_triangleLabeling_one,
  ``HigherToposTheory.NCategoryConditionIndependence.triangleLabeling_edge_eq_σ,
  ``HigherToposTheory.NCategoryConditionIndependence.triangleLabeling_edge_hom_eq,
  ``HigherToposTheory.NCategoryConditionIndependence.triangleLabeling_condition1,
  ``HigherToposTheory.NCategoryConditionIndependence.bijective_nerveAdjunction_unit_triangleLabeling_zero,
  ``HigherToposTheory.NCategoryConditionIndependence.bijective_nerveAdjunction_unit_triangleLabeling_one,
  ``HigherToposTheory.NCategoryConditionIndependence.bijective_boundary_ι_comp_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.degenerateTriangle,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateTriangle,
  ``HigherToposTheory.NCategoryConditionIndependence.degenerateTriangle_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateTriangle_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.degenerateTriangle_mem_degenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.nondegenerateTriangle_mem_nonDegenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.degenerateTriangle_ne_nondegenerateTriangle,
  ``HigherToposTheory.NCategoryConditionIndependence.boundary_comp_degenerateTriangle_eq,
  ``HigherToposTheory.NCategoryConditionIndependence.not_condition2_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.triangleLabeling_map_nerve_eq,
  ``HigherToposTheory.NCategoryConditionIndependence.not_mono_to_nerve_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_mono_nerveAdjunction_unit_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_isIso_nerveAdjunction_unit_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_isNCategory_one_triangleLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.hasLiftingProperty_terminal_from_edgeLabeling_of_mono,
  ``HigherToposTheory.NCategoryConditionIndependence.kanComplex_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.quasicategory_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.unique_edgeLabeling_zero,
  ``HigherToposTheory.NCategoryConditionIndependence.bijective_boundary_ι_comp_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.edgeLabeling_condition2,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOfFin,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOfFin_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOne,
  ``HigherToposTheory.NCategoryConditionIndependence.loopTwo,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOne_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.loopTwo_label_id,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOne_mem_nonDegenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.loopTwo_mem_nonDegenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.loopOne_ne_loopTwo,
  ``HigherToposTheory.NCategoryConditionIndependence.boundary_comp_loopOne_eq,
  ``HigherToposTheory.NCategoryConditionIndependence.loopCylinderLabelFn,
  ``HigherToposTheory.NCategoryConditionIndependence.loopCylinderLabelFn_eq_zero_of_degenerate,
  ``HigherToposTheory.NCategoryConditionIndependence.loopHomotopyCylinder,
  ``HigherToposTheory.NCategoryConditionIndependence.loopHomotopyCylinder_app_label,
  ``HigherToposTheory.NCategoryConditionIndependence.ι₀_comp_loopHomotopyCylinder,
  ``HigherToposTheory.NCategoryConditionIndependence.ι₁_comp_loopHomotopyCylinder,
  ``HigherToposTheory.NCategoryConditionIndependence.boundary_whiskerRight_comp_loopHomotopyCylinder,
  ``HigherToposTheory.NCategoryConditionIndependence.cylinderEdge_loopHomotopyCylinder,
  ``HigherToposTheory.NCategoryConditionIndependence.isHomotopicRelOver_loopOne_loopTwo,
  ``HigherToposTheory.NCategoryConditionIndependence.not_condition1_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.edgeLabeling_map_nerve_eq,
  ``HigherToposTheory.NCategoryConditionIndependence.not_mono_to_nerve_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_mono_nerveAdjunction_unit_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_isIso_nerveAdjunction_unit_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.not_isNCategory_one_edgeLabeling,
  ``HigherToposTheory.NCategoryConditionIndependence.exists_kanComplex_condition1_not_condition2,
  ``HigherToposTheory.NCategoryConditionIndependence.exists_kanComplex_condition2_not_condition1
]

-- Downstream plain-root-import usability check at symbolic universe `u`.
example :
    labelAt (SSet.yonedaEquiv degenerateTriangle.{u}) (𝟙 ⦋2⦌) = ULift.up false ∧
    labelAt (SSet.yonedaEquiv nondegenerateTriangle.{u}) (𝟙 ⦋2⦌) = ULift.up true ∧
    labelAt (SSet.yonedaEquiv loopOne.{u}) (𝟙 ⦋1⦌) = ULift.up 1 ∧
    labelAt (SSet.yonedaEquiv loopTwo.{u}) (𝟙 ⦋1⦌) = ULift.up 2 ∧
    ¬ IsNCategory 1 triangleLabeling.{u} ∧
    ¬ IsNCategory 1 edgeLabeling.{u} :=
  ⟨degenerateTriangle_label_id, nondegenerateTriangle_label_id,
    loopOne_label_id, loopTwo_label_id,
    not_isNCategory_one_triangleLabeling, not_isNCategory_one_edgeLabeling⟩
