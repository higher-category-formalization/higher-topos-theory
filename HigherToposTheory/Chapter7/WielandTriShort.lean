module

public import HigherToposTheory.Chapter7.WielandTriLast

/-!
# The two short cases of the symmetric binomial sums
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- For `m = 0` or `m = 1`, the low sum has just its diagonal term.
Vanishing at `n` leaves only the penultimate entry in the reflected sum. -/
theorem tri_short (T : ℕ → G) (n m : ℕ) (hn : 2 ≤ n) (hm : m < 2)
    (ht : ∀ s, n < s → T s = 0) (hs : TriSymmetry T n m) (hz : T n = 0) :
    T m = T (n - 1) := by
  have h := hs m le_rfl
  rw [Nat.add_sub_cancel, triSum_last T n ht hn, hz, smul_zero, add_zero] at h
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
    simpa [triSum, Finset.sum_range_succ] using h

end HigherToposTheory.WielandTower
