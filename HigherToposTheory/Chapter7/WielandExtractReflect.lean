module

public import HigherToposTheory.Chapter7.WielandExtractBase
import HigherToposTheory.Chapter7.WielandExtractTerm
import Mathlib.Algebra.BigOperators.Intervals

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Reversing the reflected row combination leaves only the terms with inner index
at most half the left index. -/
theorem reflect (T : ℕ → G) (k a b n : ℕ) (hb : b ≤ n) (ha : a < 2*b)
    (hk : n+a < 2^k) (hz : ∀ u ≤ n, n-b+2*u < a → T (n-u) = 0) :
    (∑ s ∈ Finset.range (n+1), coeff (2^k-1-(n-b)) (n-b) (fun r => 2*n-a+r) s • T s) =
      ∑ u : Fin (a/2+1), ((b-u.val-1).choose (a-2*u.val) : ZMod 2) • T (n-u.val) := by
  rw [← Finset.sum_range_reflect, Nat.add_sub_cancel]
  have cut : (Finset.range (n+1)).filter (fun u => u ≤ a/2) = Finset.range (a/2+1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_congr rfl (fun u hu => by
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    exact term T k a b n u hb ha hk h (hz u h)), ← Finset.sum_filter, cut, Finset.sum_range]

end HigherToposTheory.WielandTower.Extract
