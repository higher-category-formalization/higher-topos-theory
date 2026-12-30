module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.OMinimalTypeSpaceDimension`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.OMinimal.oRank
  , ``HigherToposTheory.OMinimal.oRank_le
  , ``HigherToposTheory.OMinimal.oRank_eq_zero_iff
  , ``HigherToposTheory.OMinimal.oRank_union
  , ``HigherToposTheory.OMinimal.oRank_perm
  , ``HigherToposTheory.OMinimal.RawCell.exists_perm_graph_over_open
  , ``HigherToposTheory.OMinimal.oRank_closure_sdiff_lt
  , ``HigherToposTheory.OMinimal.oRank_relFrontier_lt
  , ``HigherToposTheory.OMinimal.isHeytingSpace_completeType_of_isOMinimalTheory
  , ``HigherToposTheory.OMinimal.hasHeytingDimLE_completeType_of_isOMinimalTheory
  , ``HigherToposTheory.OMinimal.hasHeytingDimLE_completeType_fin_of_isOMinimalTheory
  ]
