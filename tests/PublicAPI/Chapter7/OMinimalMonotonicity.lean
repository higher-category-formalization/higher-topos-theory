module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.OMinimalMonotonicity`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.OMinimal.IsOMinimalStructure
  , ``HigherToposTheory.OMinimal.DefinableOn
  , ``HigherToposTheory.OMinimal.presented_finite_or_exists_Ioo
  , ``HigherToposTheory.OMinimal.presented_exists_isGLB_of_bddBelow
  , ``HigherToposTheory.OMinimal.presented_exists_isLUB_of_bddAbove
  , ``HigherToposTheory.OMinimal.exists_subinterval_const_or_inj
  , ``HigherToposTheory.OMinimal.exists_subinterval_strictMono_or_strictAnti
  , ``HigherToposTheory.OMinimal.exists_subinterval_monotone_continuous
  , ``HigherToposTheory.OMinimal.monotonicity_theorem
  ]
