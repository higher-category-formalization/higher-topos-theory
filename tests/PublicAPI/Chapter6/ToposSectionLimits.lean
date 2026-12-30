module

import HigherToposTheory

-- ToposSectionLimits (HTT Lemma 6.3.3.2)
example : List Lean.Name := [
  ``HigherToposTheory.sectionSpaceBaseChangeIso,
  ``HigherToposTheory.sectionEvaluation,
  ``HigherToposTheory.IsCocartesianFibration.exists_limitDiagram_sectionSpace_id,
  ``HigherToposTheory.IsCocartesianFibration.isLimitDiagram_sectionSpace_id_iff,
  ``HigherToposTheory.isLTopMorphism_sectionEvaluation,
  ``HigherToposTheory.isLTopMorphism_into_sectionSpace_iff,
  ``HigherToposTheory.isLTopMorphism_sectionSpaceRestriction,
  ``HigherToposTheory.categoricalFibrations_sectionSpaceRestriction,
  ``HigherToposTheory.trivialKanFibrations_sectionSpaceRestriction_innerHorn,
  ``HigherToposTheory.exists_categoricalEquivalence_towerLimit_homotopyEqualizer]
