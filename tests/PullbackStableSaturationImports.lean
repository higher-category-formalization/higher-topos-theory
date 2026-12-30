module

import HigherToposTheory.Chapter6.PullbackStableSaturation
import HigherToposTheory.Chapter6.SaturatedClassCriterion

/-!
Import check for `HigherToposTheory.Chapter6.PullbackStableSaturation` and the modules on which it
is built.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``EdgeClass.HomMem,
  ``EdgeClass.homMem_left_iff,
  ``EdgeClass.homMem_right_iff,
  ``EdgeClass.exists_factorization,
  ``EdgeClass.ExtendsArrows,
  ``EdgeClass.isCartesianHom_of_extendsArrows,
  ``EdgeClass.extendsArrows_of_isMonoHom,
  ``EdgeClass.homMem_left_of_comp_extendsArrows,
  ``EdgeClass.exists_isIso_comp_eq,
  ``CartesianSquares.Squares,
  ``CartesianSquares.isColimitDiagram_comp_squaresEval_zero,
  ``CartesianSquares.isSaturated_baseChangeClass,
  ``CartesianSquares.isPullbackStableArrowClass_saturatedClosure,
  ``CartesianSquares.mem_right_of_isColimitDiagram,
  ``isSaturated_of_colimit_of_comp,
  ``PullbackStableSaturation.isStronglySaturated_saturatedClosure,
  ``PullbackStableSaturation.stronglySaturatedClosure_eq_and_isPullbackStable]
