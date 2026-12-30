module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.admitsSmallColimits_rTop,
   ``HigherToposTheory.admitsCountableColimits_rTop,
   ``HigherToposTheory.edge_mem_rTopEt_iff_of_areHomotopic,
   ``HigherToposTheory.range_positive_le_rTopEt_iff,
   ``HigherToposTheory.range_le_rTopEt_of_isLeftKan_positiveIndexMap,
   ``HigherToposTheory.exists_leftKanExtension_positiveIndexMap_rTopEt,
   ``HigherToposTheory.augmentedOrdinaryVertex,
   ``HigherToposTheory.range_forget_le_rTopEt_of_isLeftKan_indexInclusion,
   ``HigherToposTheory.exists_etaleSimplicialResolution_of_coequalizer,
   ``HigherToposTheory.etaleCoequalizerLeg_of_etaleRealizationLeg,
   ``HigherToposTheory.EtaleGroupoidResolution,
   ``HigherToposTheory.etaleRealizationLeg_iff_of_etaleGroupoidResolution,
   ``HigherToposTheory.etaleCoequalizerLeg_of_etaleGroupoidRealizations,
   ``HigherToposTheory.terminalShift_rTopEt_realizes,
   ``HigherToposTheory.isCartesianTransformation_terminalShift_rTopEt]
