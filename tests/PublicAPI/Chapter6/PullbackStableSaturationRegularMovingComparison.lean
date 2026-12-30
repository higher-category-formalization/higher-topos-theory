module

import HigherToposTheory

open HigherToposTheory

-- PullbackStableSaturationRegularMovingComparison (HTT Proposition 6.2.1.2)
example : List Lean.Name :=
  [``PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure,
    ``PullbackStableSaturation.exists_smallGeneration_pullbackStableClosure]
