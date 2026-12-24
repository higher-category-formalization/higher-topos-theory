module

import HigherToposTheory.Chapter1.ReedyStructureData
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.Order.Fin.Basic

/-! The three-element chain carries a direct and an inverse Reedy structure. Their strict steps
run in opposite directions, so the specified factorization system is genuine data. A Reedy
structure on the simplex category is pinned down by declaring its left maps to be the
surjections. -/

namespace HigherToposTheory.Examples

open CategoryTheory

private abbrev Chain := Fin 3

example : reedyStep (ReedyCategory.ofWellFoundedLT Chain).left
      (ReedyCategory.ofWellFoundedLT Chain).right 0 2 ∧
    ¬ reedyStep (ReedyCategory.ofWellFoundedLT Chain).left
      (ReedyCategory.ofWellFoundedLT Chain).right 2 0 ∧
    reedyStep (ReedyCategory.ofWellFoundedGT Chain).left
      (ReedyCategory.ofWellFoundedGT Chain).right 2 0 ∧
    ¬ reedyStep (ReedyCategory.ofWellFoundedGT Chain).left
      (ReedyCategory.ofWellFoundedGT Chain).right 0 2 := by
  simp only [ReedyCategory.ofWellFoundedLT_left, ReedyCategory.ofWellFoundedLT_right,
    ReedyCategory.ofWellFoundedGT_left, ReedyCategory.ofWellFoundedGT_right,
    reedyStep_isomorphisms_top_iff, reedyStep_top_isomorphisms_iff]
  decide

example : ReedyCategory.ofWellFoundedLT Chain ≠ ReedyCategory.ofWellFoundedGT Chain :=
  ReedyCategory.ofWellFoundedLT_ne_ofWellFoundedGT (show (0 : Chain) < 1 by decide)

/-- Any Reedy structure on the chain in which every map is a right map is the direct one. -/
example (R : ReedyCategory Chain) (h : R.right = ⊤) : R = ReedyCategory.ofWellFoundedLT Chain :=
  ReedyCategory.ext_right h

/-- Any Reedy structure on the simplex category whose left maps are the surjections is the
structure of Example A.2.9.5. -/
example (R : ReedyCategory SimplexCategory)
    (h : ∀ {m n : SimplexCategory} (f : m ⟶ n), R.left f ↔ Function.Surjective f.toOrderHom) :
    R = simplexReedyCategory := by
  refine ReedyCategory.ext_left ?_
  ext m n f
  rw [h, simplexReedyCategory_left_iff]

end HigherToposTheory.Examples
