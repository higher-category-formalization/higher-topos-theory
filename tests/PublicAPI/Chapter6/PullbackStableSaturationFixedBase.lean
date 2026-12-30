module

import HigherToposTheory

-- PullbackStableSaturationFixedBase (HTT Proposition 6.2.1.2, assertions (*) and (*′))
example : List Lean.Name :=
  [``HigherToposTheory.PullbackStableSaturation.FixedBase.pullback_mem,
    ``HigherToposTheory.PullbackStableSaturation.FixedBase.pullback_pushout_mem,
    ``HigherToposTheory.PullbackStableSaturation.FixedBase.pullback_mem_of_ind,
    ``HigherToposTheory.PullbackStableSaturation.FixedBase.pullback_pushout_mem_of_ind,
    ``HigherToposTheory.PullbackStableSaturation.FixedBase.pullback_regular_tower_mem]
