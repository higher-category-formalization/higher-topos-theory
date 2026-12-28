module

public import HigherToposTheory.Chapter7.WielandExtractBase

/-!
# Binomial combinations of triangular sums
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Collect the coefficient of each supported entry across the selected rows. -/
theorem expand (T : ℕ → G) (n w m : ℕ) (f : ℕ → ℕ) (ht : ∀ s, n < s → T s = 0) :
    (∑ r ∈ Finset.range (m + 1), (w.choose r : ZMod 2) • triSum T (f r)) =
      ∑ s ∈ Finset.range (n + 1), coeff w m f s • T s := by
  have row (j : ℕ) : triSum T j = ∑ s ∈ Finset.range (n + 1), cell j s • T s := by
    unfold triSum
    apply Finset.sum_congr_of_eq_on_inter
    · intro s _ hs
      rw [Finset.mem_range] at hs
      rw [ht s (by omega), smul_zero]
    · intro s _ hs
      rw [Finset.mem_range] at hs
      rw [cell, ite_eq_right (by omega), zero_smul]
    · intro s hs _
      rw [Finset.mem_range] at hs
      rw [cell, ite_eq_left (by omega)]
  simp only [row, Finset.smul_sum, coeff, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

end HigherToposTheory.WielandTower.Extract
