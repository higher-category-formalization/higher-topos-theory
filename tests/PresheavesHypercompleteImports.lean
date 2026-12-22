module

import HigherToposTheory.Chapter7.PresheavesHypercomplete

/-!
A `module` import of `HigherToposTheory.Chapter7.PresheavesHypercomplete` exposes the hypercomplete
∞-topos of presheaves and the failure of HTT Remark 6.5.1.15 for `n = ∞`, together with the
vocabulary of the statements.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsNConnective.isIso_homMk_presheaves, ``hypercompletion_presheaves_eq_top,
    ``hypercompletion_eq_top_of_iso_presheaves,
    ``exists_isNConnective_top_forall_not_areHomotopic_map,
    ``exists_isNConnective_top_forall_not_areHomotopic_map_presheaves,
    ``IsInfinityTopos.not_forall_exists_isNConnective_top_map_areHomotopic]

-- Every object of `P(C)` is hypercomplete.
example (C : SSet.{u}) [C.Quasicategory] (F : (presheaves C) _⦋0⦌) :
    F ∈ (hypercompletion (presheaves C)).obj (op ⦋0⦌) :=
  hypercompletion_presheaves_eq_top C ▸ trivial
