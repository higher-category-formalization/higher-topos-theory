module

import HigherToposTheory

open HigherToposTheory.TruncationTowerFibration

-- Homotopy-limit convergence reformulation of Postnikov towers (HTT Remark 5.5.6.24)
example : List Lean.Name := [
  ``uliftPretowerNerveIso,
  ``uliftPostnikovNerveIso,
  ``uliftPostnikovNerveIso_pretowerNerveInclusion,
  ``uliftPretowerIndexIso,
  ``uliftTowerIndexIso,
  ``uliftTowerIndexIso_pretowerInclusion,
  ``uliftTowerIndexIso_inv_topVertex,
  ``uliftTowerIndexIso_inv_natVertex,
  ``towerOfClassifier,
  ``exists_classifier_topFiber_equivalence,
  ``exists_classifier_natFiber_equivalence,
  ``areEquivalentFunctors_classifier_topToNat,
  ``areEquivalentFunctors_classifier_natToNat,
  ``hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration,
  ``hasConvergentPostnikovTowers_iff_isLimitDiagram_of_classifiesCocartesianFibration,
  ``exists_truncationTowerClassifier_of_reflectiveTruncations,
  ``exists_truncationTowerClassifier_of_isPresentableQuasicategory,
  ``exists_truncationTowerClassifier_of_isInfinityTopos]
