module

public import HigherToposTheory.Chapter7.WielandExtractBase
import Mathlib.Data.Nat.Choose.Vandermonde

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- Vandermonde's identity for the rows indexed by `m - r` of the triangular sum. -/
theorem low (w m s : ℕ) :
    coeff w m (fun r => m - r) s =
      if s ≤ m then ((w + s).choose (m - s) : ZMod 2) else 0 := by
  simp only [coeff]
  split
  · rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
    refine (Finset.sum_subset (Finset.range_mono (show m - s + 1 ≤ m + 1 by omega)) ?_).symm.trans ?_
    · intro r hr h
      simp only [Finset.mem_range] at hr h
      rw [cell, ite_eq_right (by omega), mul_zero]
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_range] at hr
      rw [cell, ite_eq_left (by omega), Nat.cast_mul, show m - r - s = m - s - r by omega]
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [cell, ite_eq_right (by omega), mul_zero]

end HigherToposTheory.WielandTower.Extract
