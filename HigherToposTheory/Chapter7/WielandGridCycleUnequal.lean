module

public import HigherToposTheory.Chapter7.WielandGridCycleAW

/-! # Swapped cup products on shuffles of unequal degrees -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath SimplicialEilenbergMacLane SimplicialSteenrod

variable {X Y : SSet.{0}} {p q : ℕ}

/-- In unequal degrees one of the two Alexander–Whitney faces projects to a
strictly smaller simplex, so normalization kills every swapped summand. -/
theorem unequal (h : p ≠ q) (f : Y ⟶ EM p) (g : X ⟶ EM q)
    (u : X _⦋p⦌) (v : Y _⦋q⦌) :
    ∑ a : Grid p q, emEval (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g)) (shuffle u v a) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [eval_swap]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · apply mul_eq_zero_of_right
    exact (g.app _ u).1.2 _ fun hm =>
      hlt.not_ge (SimplexCategory.le_of_mono (backFace p q ≫ left a))
  · apply mul_eq_zero_of_left
    exact (f.app _ v).1.2 _ fun hm =>
      hgt.not_ge (SimplexCategory.le_of_mono (frontFace p q ≫ right a))

end HigherToposTheory.WielandTower.GridCycle
