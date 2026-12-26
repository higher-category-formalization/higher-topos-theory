module

import HigherToposTheory

open HigherToposTheory.TruncationTowerFibration

-- Unconditional truncation tower coCartesian fibrations for presentable ∞-categories (HTT 5.5.6.24)
example : List Lean.Name := [
  ``isCocartesianFibration_proj_of_isPresentableQuasicategory,
  ``isCocartesianFibration_pretowerProj_of_isPresentableQuasicategory,
  ``isCocartesianFibration_topToNatCorrespondence_of_isPresentableQuasicategory,
  ``isCocartesianFibration_natToNatCorrespondence_of_isPresentableQuasicategory]
