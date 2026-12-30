module

import HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization

/-!
Import and exposure check for `HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization`.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``restrictObjectProperty,
  ``IsReflectiveSubcategory.restrictObjectProperty,
  ``mem_invertedArrows_restrict_iff,
  ``invertedArrows_subset_of_le,
  ``IsAccessibleLeftExactLocalization.exists_restrict,
  ``invertedMonomorphisms,
  ``topologicalPart,
  ``IsTopologicalCotopologicalFactorization,
  ``reflectsIsoOnMonomorphisms_iff_invertedMonomorphisms,
  ``IsLeftExact.isPullbackStable_invertedMonomorphisms,
  ``le_topologicalPart,
  ``IsAccessibleLeftExactLocalization.exists_topologicalPartLocalization,
  ``IsAccessibleLeftExactLocalization.isTopologicalCotopologicalFactorization,
  ``IsTopologicalCotopologicalFactorization.eq_topologicalPart,
  ``IsTopologicalCotopologicalFactorization.unique,
  ``IsAccessibleLeftExactLocalization.existsUnique_factorization,
  ``IsAccessibleLeftExactLocalization.topologicalPart_eq_of_isTopologicalLocalization,
  ``IsAccessibleLeftExactLocalization.isCotopologicalLocalization_iff_topologicalPart_eq_top]

-- The definitions unfold outside of their module.
example {X Y : SSet.{1}} [X.Quasicategory] (F : X ⟶ Y) :
    invertedMonomorphisms F = invertedArrows F ∩ monomorphismArrows X := rfl
