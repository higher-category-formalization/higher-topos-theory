module

public import HigherToposTheory.Chapter7.WielandExtractBase
import Mathlib.Data.Nat.Choose.Vandermonde

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- The weight of the entry at `n - u` in the reflected rows, provided the
row range contains the entire support of the binomial convolution. -/
theorem high (w a n m u : ℕ) (hu : u ≤ n) (ha : a ≤ 2 * n) (h : a ≤ m + 2 * u) :
    coeff w m (fun r => 2 * n - a + r) (n - u) =
      if 2 * u ≤ a then ((w + (n - u)).choose (a - 2 * u) : ZMod 2) else 0 := by
  have vanish (r : ℕ) (hr : a < 2 * u + r) : cell (2 * n - a + r) (n - u) = 0 := by
    rw [cell, ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  simp only [coeff]
  split
  · have sub : Finset.range (a - 2 * u + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset sub, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
    · refine Finset.sum_congr rfl ?_
      intro r hr
      rw [Finset.mem_range] at hr
      rw [Nat.cast_mul, cell]
      split
      · rw [Nat.choose_symm_of_eq_add (by omega :
          n - u = (2 * n - a + r - (n - u)) + (a - 2 * u - r))]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - u < a - 2 * u - r), Nat.cast_zero]
    · intro r _ hr
      rw [Finset.mem_range] at hr
      rw [vanish r (by omega), mul_zero]
  · exact Finset.sum_eq_zero fun r _ => by rw [vanish r (by omega), mul_zero]

end HigherToposTheory.WielandTower.Extract
