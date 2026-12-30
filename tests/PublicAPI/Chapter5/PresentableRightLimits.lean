module

import HigherToposTheory

/-! Public import checks for limits in Pr^R (HTT Theorem 5.5.3.18). -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.PresentableFibrationClassification,
   ``HigherToposTheory.SectionPresentability,
   ``HigherToposTheory.sectionPresentability_of_upstream,
   ``HigherToposTheory.oppositeLimitConeDiagram_app_vertex,
   ``HigherToposTheory.conePoint_mem_prR,
   ``HigherToposTheory.exists_lift_prR_of_legs,
   ``HigherToposTheory.AdjointFunctorsAccessible,
   ``HigherToposTheory.PresentableAdmitsSmallLimits,
   ``HigherToposTheory.adjointFunctorsAccessible,
   ``HigherToposTheory.presentableAdmitsSmallLimits,
   ``HigherToposTheory.accessible_and_preservesSmallLimits_simplicialLeftConeLeg,
   ``HigherToposTheory.accessible_and_preservesSmallLimits_comparison,
   ``HigherToposTheory.prR_admitsSmallLimits_and_preservesSmallLimits_of_cones,
   ``HigherToposTheory.simplicialLeftConeLeg_mem_prR,
   ``HigherToposTheory.prR_isClosedUnderSmallLimitDiagrams,
   ``HigherToposTheory.prR_admitsSmallLimits_and_preservesSmallLimits]
