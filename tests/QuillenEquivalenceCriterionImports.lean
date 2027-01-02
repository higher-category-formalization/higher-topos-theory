module

import HigherToposTheory

/-! The comparison and criterion are available through the Book's public root. -/

open HigherToposTheory

example : List Lean.Name :=
  [``IsQuillenAdjunction.derivedAdjunction,
    ``IsQuillenAdjunction.map_trivialFibration,
    ``IsQuillenAdjunction.derived_homEquiv,
    ``IsQuillenAdjunction.left_isEquivalence_iff_right,
    ``IsQuillenAdjunction.left_isEquivalence_iff_criterion,
    ``IsQuillenAdjunction.right_isEquivalence_iff_criterion]
