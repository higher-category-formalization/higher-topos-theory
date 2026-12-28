module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``fixedReplacementTargetVertex_eq, ``fixedReplacementTargetChartUnitIso,
    ``fixedCoherentMountedTargetIso, ``fixedCoherentMountedTargetIso_inv_comp]
