module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``completedPresheafHomChart, ``completedPresheafProjection_eq_homChart,
    ``fixedChartNativeDiagram]
