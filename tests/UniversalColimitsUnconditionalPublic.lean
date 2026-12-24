module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``exists_classifiesCartesianFibration,
   ``exists_classifiesCartesianFibration_arrowTarget,
   ``presentable_and_universalColimits_iff_classified_by_prLOp,
   ``presentable_and_universalColimits_iff_classified_by_largePrLOp]
