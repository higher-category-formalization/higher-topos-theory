module

import HigherToposTheory

-- PullbackStableSaturationCompactGenerators (HTT Proposition 6.2.1.2, compact closure S′)
example : List Lean.Name :=
  [``HigherToposTheory.PullbackStableSaturation.CompactGenerators,
    ``HigherToposTheory.PullbackStableSaturation.compactGenerators_strongClosure_le,
    ``HigherToposTheory.PullbackStableSaturation.strongClosure_eq_stronglySaturatedClosure,
    ``HigherToposTheory.PullbackStableSaturation.pullbackStableClosure,
    ``HigherToposTheory.PullbackStableSaturation.HasPullbacksCommutingWithFilteredColimits]
