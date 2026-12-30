module

import HigherToposTheory

-- EtaleColimitEdgeDetection (partial toward HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c))
example : List Lean.Name :=
  [``HigherToposTheory.EtaleColimitEdgeDetection.edge_mem_rTopEt_of_areHomotopic,
   ``HigherToposTheory.EtaleColimitEdgeDetection.edge_mem_lTopEt_of_opEdgeMap_rTopEt,
   ``HigherToposTheory.EtaleColimitEdgeDetection.edge_mem_rTopEt_of_opEdgeMap_rTopOpToLTop,
   ``HigherToposTheory.EtaleColimitEdgeDetection.exists_limitDiagram_sliceBaseOp,
   ``HigherToposTheory.EtaleColimitEdgeDetection.isLimitDiagram_etaleSliceFunctor_comp_inclusion,
   ``HigherToposTheory.EtaleColimitEdgeDetection.EtaleSliceFullFaithfulnessHypothesis,
   ``HigherToposTheory.EtaleColimitEdgeDetection.categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful,
   ``HigherToposTheory.EtaleColimitEdgeDetection.etaleColimitEdgeDetection_of_etaleSliceFullFaithfulness,
   ``HigherToposTheory.EtaleColimitEdgeDetection.admitsSmallColimits_rTopEt_of_etaleSliceFullFaithfulness,
   ``HigherToposTheory.EtaleColimitEdgeDetection.preservesSmallColimits_rTopEt_ι_of_etaleSliceFullFaithfulness,
   ``HigherToposTheory.EtaleColimitEdgeDetection.colimitLeg_mem_rTopEt_of_etaleSliceFullFaithfulness,
   ``HigherToposTheory.EtaleColimitEdgeDetection.etaleSmallColimits_and_remark_6_3_5_2_c_of_etaleSliceFullFaithfulness]
