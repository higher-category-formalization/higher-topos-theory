module

import HigherToposTheory

open HigherToposTheory

-- LTopPullbackTopoi (HTT Propositions 6.3.2.2 and 6.3.2.3)
example : List Lean.Name :=
  [``isInfinityTopos_of_joyalHomotopyCartesian,
    ``isInfinityTopos_and_isLTopMorphism_iff_of_joyalHomotopyCartesian,
    ``isInfinityTopos_pullback_topos, ``pullbackToposHypothesis, ``admitsSmallLimitsOfSize_LTop,
    ``preservesSmallLimitsOfSize_LTop_ι]
