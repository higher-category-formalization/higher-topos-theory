module

import HigherToposTheory

open HigherToposTheory.FiberwiseLeftKanExtension

example : List Lean.Name :=
  [``fiberSource_isStrictFiber, ``isCocartesianFibration_commaToBase, ``fiberComma_isPullback,
    ``fiberCommaIn_projection, ``fiberCommaIn_evaluation, ``isRightAnodyne_fiberCommaIn,
    ``isPointwiseLeftKan_iff_fibers, ``identityLeftExtension_isLeftKan_iff_fibers]
