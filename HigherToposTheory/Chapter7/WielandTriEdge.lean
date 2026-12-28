module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# Upper edge of a truncated triangular sum

At indices `2 * n` and `2 * n - 1`, the binomial coefficient vanishes below
`n` and the truncation kills every entry above `n`.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

private theorem triSum_single_top (T : ℕ → G) (n j : ℕ) (ht : ∀ s, n < s → T s = 0)
    (hn : n ≤ j) (hj : 2 * n ≤ j + 1) :
    triSum T j = (n.choose (j - n) : ZMod 2) • T n := by
  unfold triSum
  refine Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)) ?_
  intro s _ hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Nat.choose_eq_zero_of_lt (show s < j - s by omega), Nat.cast_zero, zero_smul]
  · rw [ht s h, smul_zero]

/-- The last coefficient of the truncated sum is one. -/
theorem triSum_edge (T : ℕ → G) (n : ℕ) (ht : ∀ s, n < s → T s = 0) :
    triSum T (2 * n) = T n := by
  rw [triSum_single_top T n _ ht (by omega) (by omega), show 2 * n - n = n by omega,
    Nat.choose_self, Nat.cast_one, one_smul]

/-- The penultimate coefficient is the parity of the truncation index. -/
theorem triSum_near (T : ℕ → G) (n : ℕ) (ht : ∀ s, n < s → T s = 0) (hn : 2 ≤ n) :
    triSum T (2 * n - 1) = (n : ZMod 2) • T n := by
  rw [triSum_single_top T n _ ht (by omega) (by omega), show 2 * n - 1 - n = n - 1 by omega,
    Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]

end HigherToposTheory.WielandTower
