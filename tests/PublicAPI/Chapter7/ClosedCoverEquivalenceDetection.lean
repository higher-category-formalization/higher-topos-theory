module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.ClosedCoverEquivalenceDetection`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.ClosedCoverEquivalenceDetection.exists_globalSection_of_isFinal_sheafPullback_closedCover
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.isIso_of_forall_isIso_sheafPullback_closedCover
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.exists_closedExhaustionEquivalence_geometricMorphism
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.isLimitDiagram_and_isColimitDiagram_closedExhaustion
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration
  , ``HigherToposTheory.ClosedCoverEquivalenceDetection.isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_closedSucc ]
