module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.OMinimalCells`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.OMinimal.DefinableFn
  , ``HigherToposTheory.OMinimal.RawCell
  , ``HigherToposTheory.OMinimal.RawCell.base
  , ``HigherToposTheory.OMinimal.RawCell.dim
  , ``HigherToposTheory.OMinimal.RawCell.dim_le
  , ``HigherToposTheory.OMinimal.RawCell.carrier
  , ``HigherToposTheory.OMinimal.RawCell.IsValid
  , ``HigherToposTheory.OMinimal.RawCell.nonempty
  , ``HigherToposTheory.OMinimal.RawCell.definable
  , ``HigherToposTheory.OMinimal.RawCell.isOpen_of_dim_eq
  , ``HigherToposTheory.OMinimal.RawCell.dim_le_of_subset
  , ``HigherToposTheory.OMinimal.RawCell.subset_finite_union_exists_dim_ge
  , ``HigherToposTheory.OMinimal.RawCell.interior_closure_eq_empty_of_dim_lt
  , ``HigherToposTheory.OMinimal.CellDecomp
  , ``HigherToposTheory.OMinimal.CellDecomp.CompatibleWith
  ]
