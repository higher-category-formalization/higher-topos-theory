module

import HigherToposTheory.Chapter5.EdgeFunctorAdjoints

open HigherToposTheory

example : List Lean.Name :=
  [``IntervalCorrespondence.exists_isAssociatedLeft,
    ``IntervalCorrespondence.isCocartesianFibration_iff_exists_leftAdjoint,
    ``IsCartesianFibration.isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint,
    ``IsCartesianFibration.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint]
