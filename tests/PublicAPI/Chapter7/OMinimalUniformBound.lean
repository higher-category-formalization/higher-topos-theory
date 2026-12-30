module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.OMinimalUniformBound`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.OMinimal.HasAltChain
  , ``HigherToposTheory.OMinimal.presented_frontier_finite
  , ``HigherToposTheory.OMinimal.presented_const_on_Ioo_of_disjoint_frontier
  , ``HigherToposTheory.OMinimal.frontier_ncard_le_of_not_hasAltChain
  , ``HigherToposTheory.OMinimal.IsOMinimalTheory
  , ``HigherToposTheory.OMinimal.HasUniformFrontierBound
  , ``HigherToposTheory.OMinimal.exists_uniform_altChain_bound
  , ``HigherToposTheory.OMinimal.hasUniformFrontierBound_of_isOMinimalTheory
  ]
