module

import HigherToposTheory

-- EtaleSmallColimitsAssembly (partial toward HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c))
example : List Lean.Name :=
  [``HigherToposTheory.EtaleSmallColimitsAssembly.PreservesCoequalizers,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.preservesPushouts_of_preservesCoequalizers,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.small_of_hasCardinalLT,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.exists_regular_hasCardinalLT_nonDegenerate,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.admitsKappaSmallCoproducts_of_admitsSmallCoproducts,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.preservesKappaSmallCoproducts_of_preservesSmallCoproducts,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.walkingParallelPairIsoPositiveIndex,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.coequalizerShapeIsoPositiveNerve,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.EtaleGroupoidRealizationEtale,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.nonempty_etaleGroupoidResolution_of_inputs,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.etaleCoequalizerLeg_of_inputs,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.range_coequalizerCone_le_rTopEt_of_inputs,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.EtaleColimitEdgeDetection,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.exists_isCoequalizerDiagram_rTopEt,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.admitsCoequalizers_rTopEt,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.preservesCoequalizers_rTopEt_ι,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.admitsSmallColimits_rTopEt,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.preservesSmallColimits_rTopEt_ι,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.colimitLeg_mem_rTopEt_of_smallDiagram,
   ``HigherToposTheory.EtaleSmallColimitsAssembly.etaleSmallColimits_and_remark_6_3_5_2_c]
