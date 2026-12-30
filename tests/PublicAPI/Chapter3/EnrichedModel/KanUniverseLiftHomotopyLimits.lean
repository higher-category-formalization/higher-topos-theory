module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.EnrichedModel.preservesColimits_ssetULift
  , ``HigherToposTheory.EnrichedModel.preservesLimits_ssetULift
  , ``HigherToposTheory.EnrichedModel.ssetChangeBaseLift
  , ``HigherToposTheory.EnrichedModel.fullyFaithful_ssetChangeBaseLift
  , ``HigherToposTheory.EnrichedModel.enrichedWeakEquivalences_ssetChangeBaseLift_iff
  , ``HigherToposTheory.EnrichedModel.cofibration_ssetULift
  , ``HigherToposTheory.EnrichedModel.cofibrations_ssetChangeBaseLift
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_ssetULift_preservesHomotopyLimit
  , ``HigherToposTheory.EnrichedModel.changeBaseLift_ssetULift_preservesHomotopyLimit_topCone
  ]
