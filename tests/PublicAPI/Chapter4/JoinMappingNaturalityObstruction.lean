module

import HigherToposTheory

/-!
Root-export API smoke test for `HigherToposTheory.Chapter4.JoinMappingNaturalityObstruction`
(HTT Remark 4.1.1.6 stronger naturality obstruction on quasicategory triples, Hub `#4115`).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.rigidIntervalKan,
    ``HigherToposTheory.rigidIntervalKanIncl,
    ``HigherToposTheory.rigidIntervalKanInvolution,
    ``HigherToposTheory.rigidIntervalKanInvolution_comp_self,
    ``HigherToposTheory.rigidIntervalKanIncl_fixed,
    ``HigherToposTheory.rigidIntervalKanIncl_injective,
    ``HigherToposTheory.rigidIntervalKan_fixed_iff,
    ``HigherToposTheory.rigidIntervalKan_kanComplex,
    ``HigherToposTheory.rigidIntervalKan_no_fixed_reverse_edge,
    ``HigherToposTheory.rigidIntervalKan_exists_reverse_edge,
    ``HigherToposTheory.twoObjSimplicialCat,
    ``HigherToposTheory.twoObjSimplicialCatMap,
    ``HigherToposTheory.isFibrantSimplicialCategory_twoObjSimplicialCat,
    ``HigherToposTheory.twoObjCoherentNerve,
    ``HigherToposTheory.twoObjCoherentNerveMap,
    ``HigherToposTheory.quasicategory_twoObjCoherentNerve,
    ``HigherToposTheory.twoObjLeftPoint,
    ``HigherToposTheory.twoObjRightPoint,
    ``HigherToposTheory.twoObjLeftPoint_naturality,
    ``HigherToposTheory.twoObjRightPoint_naturality,
    ``HigherToposTheory.joinMappingBridgePointEval,
    ``HigherToposTheory.joinMappingBridgePointEval_leftVertex,
    ``HigherToposTheory.joinMappingBridgePointEval_rightVertex,
    ``HigherToposTheory.joinMappingBridgePointEval_naturality,
    ``HigherToposTheory.twoObjMiddleToHom,
    ``HigherToposTheory.twoObjMiddleToHom_naturality,
    ``HigherToposTheory.twoObjLeftMappingVertex,
    ``HigherToposTheory.twoObjLeftMappingVertex_naturality,
    ``HigherToposTheory.twoObjLeftMappingEdge,
    ``HigherToposTheory.twoObjLeftMappingEdge_naturality,
    ``HigherToposTheory.twoObjLeftMappingEdge_d1,
    ``HigherToposTheory.twoObjLeftMappingEdge_d0,
    ``HigherToposTheory.no_natural_twoObj_leftMappingRealization_to_hom,
    ``HigherToposTheory.no_natural_twoObj_leftMappingRealization_to_coherentHom,
    ``HigherToposTheory.no_natural_leftMappingRealization_to_coherentHom_fixedShape,
    ``HigherToposTheory.no_natural_leftMappingRealization_to_coherentHom,
    ``HigherToposTheory.exists_leftMappingRealization_to_coherentHom_point ]
