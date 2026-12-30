module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``HasHomotopyDimensionLE.mono,
    ``IsLocallyOfHomotopyDimensionLE.mono,
    ``pullbackOfParallelEquivalences,
    ``HasNConnectiveLifts.of_isCoproductDiagram,
    ``GeneratesUnderSmallColimits.exists_effectiveEpimorphism_hasNConnectiveLifts,
    ``IsLocallyOfHomotopyDimensionLE.exists_effectiveEpimorphism_hasNConnectiveLifts,
    ``IsLocallyOfHomotopyDimensionLE.limitTowerBaseConnective,
    ``IsLocallyOfHomotopyDimensionLE.limitTowerLegsConnective,
    ``IsLocallyOfHomotopyDimensionLE.postnikovCriterion,
    ``IsLocallyOfHomotopyDimensionLE.hasConvergentPostnikovTowers]
