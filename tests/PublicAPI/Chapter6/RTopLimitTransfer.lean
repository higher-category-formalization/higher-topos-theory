module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter6.RTopLimitTransfer`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.mem_rTop_of_forall_edge
  , ``HigherToposTheory.isEdgeDeterminedSubcomplex_rTop
  , ``HigherToposTheory.IsClosedUnderLimitDiagramsOfShape
  , ``HigherToposTheory.IsClosedUnderSmallLimitDiagrams.isClosedUnderLimitDiagramsOfShape
  , ``HigherToposTheory.admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
  , ``HigherToposTheory.rTop_admitsLimit_and_preservesLimit_of_isClosedUnderLimitDiagramsOfShape
  ]
