module

import HigherToposTheory

/-! Public import checks for the coCartesian half of HTT Proposition 6.3.1.7. -/

example : List Lean.Name :=
  [``HigherToposTheory.isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop,
   ``HigherToposTheory.isToposFibration_iff_cocartesianClassifier_factorsThrough_LTop,
   ``HigherToposTheory.isToposFibration_iff_cocartesianClassifier_factorsThrough_LTopInAmbient]
