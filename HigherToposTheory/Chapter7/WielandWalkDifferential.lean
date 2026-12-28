module

public import HigherToposTheory.Chapter7.WielandWalkBase
import HigherToposTheory.Chapter7.WielandWalkBoundary
import HigherToposTheory.Chapter7.WielandWalkEnds
import HigherToposTheory.Chapter7.WielandWalkInterior

/-!
# The differential of the alternating shuffle

The first and last faces give two translates for each direction.
All interior faces cancel before passing to coinvariants.
-/

public section
open CategoryTheory

namespace HigherToposTheory.WielandTower.Walk

/-- The horizontal contribution is empty for zero horizontal steps.
The vertical contribution vanishes for `p = n + 1` by the support of the sum. -/
theorem shuffle_boundary (n p : ℕ) (v : V) :
    shuffle (n+1) p v ≫ (E.normalizedChainComplex R).d (n+1) n =
      (if p = 0 then 0 else shuffle n (p-1) (v + (1,0)) + shuffle n (p-1) v) +
      (shuffle n p (v + (0,1)) + shuffle n p v) := by
  rw [shuffle, Preadditive.sum_comp]
  simp only [boundary_split, Finset.sum_add_distrib]
  rw [first_sum, last_sum, Finset.sum_comm]
  simp only [interior, Finset.sum_const_zero, add_zero]
  split <;> abel

/-- Evaluation by any translation-invariant additive map kills the boundary. -/
theorem shuffle_cycle {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    (n p : ℕ) (v : V) (f : B n →+ G)
    (hf : ∀ (k : ℕ) (w : V), f (shuffle n k w) = f (shuffle n k 0)) :
    f (shuffle (n+1) p v ≫ (E.normalizedChainComplex R).d (n+1) n) = 0 := by
  have twice (x : G) : x + x = 0 := by
    rw [← neg_eq_iff_add_eq_zero, ZModModule.neg_eq_self]
  rw [shuffle_boundary]
  split <;> simp only [map_add, map_zero, hf, twice]

end HigherToposTheory.WielandTower.Walk
