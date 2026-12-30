module

import HigherToposTheory

-- LTopLimits (Cat̂∞ pullbacks, HTT 6.3.2.2 preservation/detection, conditional 6.3.2.3)
example : List Lean.Name := [
  ``HigherToposTheory.largeCatInfinityPullbackCone,
  ``HigherToposTheory.isLimitDiagram_largeCatInfinityPullbackCone,
  ``HigherToposTheory.admitsPullbacks_largeCatInfinity,
  ``HigherToposTheory.admitsSmallLimitsOfSize_of_isInfinityTopos,
  ``HigherToposTheory.admitsSmallColimitsOfSize_of_isInfinityTopos,
  ``HigherToposTheory.isLTopMorphism_of_categoricalEquivalence,
  ``HigherToposTheory.isInfinityTopos_of_categoricalEquivalence,
  ``HigherToposTheory.isLTopMorphism_of_joyalHomotopyCartesian_iff,
  ``HigherToposTheory.isLTopMorphism_of_joyalHomotopyCartesian_legs,
  ``HigherToposTheory.isLTopMorphism_into_pullback_iff,
  ``HigherToposTheory.isLTopMorphism_pullback_legs,
  ``HigherToposTheory.PullbackToposHypothesis,
  ``HigherToposTheory.exists_preserved_pullback_LTop_of_pullbackTopos,
  ``HigherToposTheory.admitsPullbacks_LTop_of_pullbackTopos,
  ``HigherToposTheory.preservesPullbacks_LTop_ι_of_pullbackTopos,
  ``HigherToposTheory.admitsSmallLimitsOfSize_LTop_of_pullbackTopos,
  ``HigherToposTheory.preservesSmallLimitsOfSize_LTop_ι_of_pullbackTopos]
