module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# The first two triangular sums after a vanishing prefix
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

private theorem prefix_eq_zero (T : ℕ → G) (r : ℕ) (hz : ∀ s, s < r → T s = 0) (j : ℕ) :
    ∑ s ∈ Finset.range r, (s.choose (j - s) : ZMod 2) • T s = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  rw [hz s (Finset.mem_range.mp hs), smul_zero]

/-- At the first possible nonzero entry, only the diagonal contributes. -/
theorem triSum_low (T : ℕ → G) (r : ℕ) (hz : ∀ s, s < r → T s = 0) :
    triSum T r = T r := by
  rw [triSum, Finset.sum_range_succ, prefix_eq_zero T r hz]
  simp

/-- One step later, the preceding entry has coefficient `r` modulo two. -/
theorem triSum_next (T : ℕ → G) (r : ℕ) (hz : ∀ s, s < r → T s = 0) :
    triSum T (r + 1) = T (r + 1) + (r : ZMod 2) • T r := by
  rw [triSum, Finset.sum_range_succ, Finset.sum_range_succ, prefix_eq_zero T r hz]
  simp [Nat.choose_one_right, add_comm]

end HigherToposTheory.WielandTower
