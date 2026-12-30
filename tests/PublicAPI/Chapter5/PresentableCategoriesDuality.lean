module

import HigherToposTheory

/-! Public import checks for HTT Corollary 5.5.3.4 (`PresentableCategoriesDuality`). -/

example : List Lean.Name :=
  [``HigherToposTheory.areHomotopic_of_comp_prRAt_ι,
   ``HigherToposTheory.ClassifiesLargeCocartesianFibration.isPresentableFibration_iff_factorsThrough_prL,
   ``HigherToposTheory.ClassifiesLargeCartesianFibration.isPresentableFibration_iff_factorsThrough_prR,
   ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.exists_classifier_prR,
   ``HigherToposTheory.exists_presentableFibration_of_prL,
   ``HigherToposTheory.exists_presentableFibration_of_prR,
   ``HigherToposTheory.PresentableFibrationOver,
   ``HigherToposTheory.presentableFibrationsEquivalent_iff_op,
   ``HigherToposTheory.PresentableFibrationClasses,
   ``HigherToposTheory.prLBijectionPresentableFibrations,
   ``HigherToposTheory.prLBijectionPresentableFibrations_apply_eq,
   ``HigherToposTheory.prRBijectionPresentableFibrations,
   ``HigherToposTheory.prRBijectionPresentableFibrations_apply_eq,
   ``HigherToposTheory.prLToPrRBijection,
   ``HigherToposTheory.prLToPrRBijection_eq_iff,
   ``HigherToposTheory.prLToPrRBijection_naturality,
   ``HigherToposTheory.prLToPrRBijection_ulift_eq,
   ``HigherToposTheory.prLToPrROpBijection,
   ``HigherToposTheory.prLToPrROpBijection_apply,
   ``HigherToposTheory.prLToPrROpBijection_naturality,
   ``HigherToposTheory.prLToPrROp,
   ``HigherToposTheory.prROpToPrL,
   ``HigherToposTheory.prLToPrROpBijection_eq_postcomp,
   ``HigherToposTheory.prROpToPrL_comp_prLToPrROp,
   ``HigherToposTheory.prLToPrROp_comp_prROpToPrL,
   ``HigherToposTheory.categoricalEquivalences_prLToPrROp,
   ``HigherToposTheory.isCategoricalEquivalence_prLToPrROp,
   ``HigherToposTheory.prLIsoPrROpHomotopyCategory,
   ``HigherToposTheory.prLToPrROp_unique_areHomotopic,
   ``HigherToposTheory.prLToPrROp_edge_isQuasicategoryLeftAdjoint]
