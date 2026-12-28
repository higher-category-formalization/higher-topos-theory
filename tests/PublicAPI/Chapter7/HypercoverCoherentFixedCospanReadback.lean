module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``jointFixedOriginalChartSquare, ``coherentFixedReplacementChart,
    ``exists_fixedCoherentCospanReadback, ``exists_fixedCoherentCospanReadback_of_site]
