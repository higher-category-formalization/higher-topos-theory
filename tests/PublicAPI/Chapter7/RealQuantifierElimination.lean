module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.RealQuantifierElimination`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.RealSemialgebraic.QFPoly
  , ``HigherToposTheory.RealSemialgebraic.QFPoly.eval
  , ``HigherToposTheory.RealSemialgebraic.IsSemialgebraic
  , ``HigherToposTheory.RealSemialgebraic.isSemialgebraic_univ
  , ``HigherToposTheory.RealSemialgebraic.isSemialgebraic_empty
  , ``HigherToposTheory.RealSemialgebraic.IsSemialgebraic.compl
  , ``HigherToposTheory.RealSemialgebraic.IsSemialgebraic.inter
  , ``HigherToposTheory.RealSemialgebraic.IsSemialgebraic.union
  , ``HigherToposTheory.RealSemialgebraic.isSemialgebraic_eq0
  , ``HigherToposTheory.RealSemialgebraic.isSemialgebraic_pos
  , ``HigherToposTheory.RealSemialgebraic.cohen_hormander
  , ``HigherToposTheory.RealSemialgebraic.mvPolyToUnivar
  , ``HigherToposTheory.RealSemialgebraic.eval_mvPolyToUnivar
  , ``HigherToposTheory.RealSemialgebraic.exists_qfPoly_projection
  , ``HigherToposTheory.RealSemialgebraic.realORingLang
  , ``HigherToposTheory.RealSemialgebraic.realORingStructure
  , ``HigherToposTheory.RealSemialgebraic.definable_iff_isSemialgebraic
  , ``HigherToposTheory.RealSemialgebraic.real_isOMinimalStructure
  , ``HigherToposTheory.RealSemialgebraic.real_hasUniformFrontierBound
  ]
