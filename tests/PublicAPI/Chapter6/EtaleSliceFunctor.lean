module

import HigherToposTheory

-- EtaleSliceFunctor (Toward HTT Remark 6.3.5.10)
example : List Lean.Name := [
  ``HigherToposTheory.EtaleSliceFunctor.lTopEdgeInverseImage,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtaleHom,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtaleHom_homMk_iff,
  ``HigherToposTheory.EtaleSliceFunctor.isMultiplicative_lTopEtaleHom,
  ``HigherToposTheory.EtaleSliceFunctor.isomorphisms_le_lTopEtaleHom,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.mem_lTopEt_vertex,
  ``HigherToposTheory.EtaleSliceFunctor.mem_lTopEt_iff,
  ``HigherToposTheory.EtaleSliceFunctor.edge_mem_lTopEt_iff,
  ``HigherToposTheory.EtaleSliceFunctor.innerFibration_lTopEt_ι,
  ``HigherToposTheory.EtaleSliceFunctor.quasicategory_lTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.edge_mem_lTopEt_of_isIso,
  ``HigherToposTheory.EtaleSliceFunctor.edge_mem_lTopEt_of_compStruct,
  ``HigherToposTheory.EtaleSliceFunctor.isIso_homMk_lTopEt_iff,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_of_comp_lTopEt_ι,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_of_comp_rTopEt_ι,
  ``HigherToposTheory.EtaleSliceFunctor.range_lTopEtOpToRTop_le_rTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtOpToRTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtOpToRTopEt_comp_ι,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtToRTopEtOp,
  ``HigherToposTheory.EtaleSliceFunctor.lTopEtToRTopEtOp_comp_ι,
  ``HigherToposTheory.EtaleSliceFunctor.range_rTopEtOpToLTop_le_lTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.rTopEtOpToLTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.rTopEtOpToLTopEt_comp_ι,
  ``HigherToposTheory.EtaleSliceFunctor.rTopEtToLTopEtOp,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_lTopEtToRTopEtOp_comp,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_rTopEtOpToLTopEt_comp,
  ``HigherToposTheory.EtaleSliceFunctor.categoricalEquivalences_lTopEtToRTopEtOp,
  ``HigherToposTheory.EtaleSliceFunctor.categoricalEquivalences_rTopEtOpToLTopEt,
  ``HigherToposTheory.EtaleSliceFunctor.etaleVertex,
  ``HigherToposTheory.EtaleSliceFunctor.underVertexEdge,
  ``HigherToposTheory.EtaleSliceFunctor.IsEtaleUnderVertex,
  ``HigherToposTheory.EtaleSliceFunctor.etaleUndercategoryInclusion,
  ``HigherToposTheory.EtaleSliceFunctor.mono_etaleUndercategoryInclusion,
  ``HigherToposTheory.EtaleSliceFunctor.range_etaleUndercategoryInclusion,
  ``HigherToposTheory.EtaleSliceFunctor.etaleUndercategoryIsoFullSub,
  ``HigherToposTheory.EtaleSliceFunctor.etaleUndercategoryIsoFullSub_hom_ι,
  ``HigherToposTheory.EtaleSliceFunctor.sliceBase,
  ``HigherToposTheory.EtaleSliceFunctor.sliceBaseOpVertex,
  ``HigherToposTheory.EtaleSliceFunctor.exists_sliceClassifier,
  ``HigherToposTheory.EtaleSliceFunctor.sliceClassifier,
  ``HigherToposTheory.EtaleSliceFunctor.classifiesCartesianFibration_sliceClassifier,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_sliceClassifier_of_classifies,
  ``HigherToposTheory.EtaleSliceFunctor.exists_leftFibration_lift_of_isInitial,
  ``HigherToposTheory.EtaleSliceFunctor.rlp_monomorphisms_leftFibration_eval_of_isInitial,
  ``HigherToposTheory.EtaleSliceFunctor.exists_coherentCylinder_leftFibration_lifts_of_isInitial,
  ``HigherToposTheory.EtaleSliceFunctor.undercategoryVertexEdge,
  ``HigherToposTheory.EtaleSliceFunctor.areHomotopic_undercategory_lifts_of_isInitial,
  ``HigherToposTheory.EtaleSliceFunctor.isInitial_sliceBaseOpVertex_of_isFinal,
  ``HigherToposTheory.EtaleSliceFunctor.exists_etaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFunctor.etaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFunctor.etaleSliceFunctor_comp_projection,
  ``HigherToposTheory.EtaleSliceFunctor.etaleSliceFunctor_at_final_isIso,
  ``HigherToposTheory.EtaleSliceFunctor.exists_undercategoryAutoequiv_of_isIso,
  ``HigherToposTheory.EtaleSliceFunctor.exists_baseTwist_areHomotopic_of_sliceLift,
  ``HigherToposTheory.EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsKan,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsSpace,
  ``HigherToposTheory.EtaleSliceFunctor.onePointSpacesVertex,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsSwapIso,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsFalseEdge,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsTrueEdge,
  ``HigherToposTheory.EtaleSliceFunctor.edgeEndpointPoint_yoneda_src,
  ``HigherToposTheory.EtaleSliceFunctor.edgeEndpointPoint_yoneda_tgt,
  ``HigherToposTheory.EtaleSliceFunctor.twoPointsFiberSwap_regression]

-- Downstream `module` usability check at symbolic universe `{u}` without `import all`.
universe u

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFunctor.etaleSliceFunctor_comp_projection hX

noncomputable example :=
  HigherToposTheory.EtaleSliceFunctor.categoricalEquivalences_lTopEtToRTopEtOp.{u}

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFunctor.isEssentiallySurjective_etaleSliceFunctor hX
