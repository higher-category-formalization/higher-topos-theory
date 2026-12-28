module

public import HigherToposTheory.Chapter7.WielandExtractBase
import HigherToposTheory.Chapter7.WielandExtractSum
import HigherToposTheory.Chapter7.WielandExtractInverse
import HigherToposTheory.Chapter7.WielandExtractReflect

/-!
# Extracting an entry from symmetric triangular sums

Weight both sides of each symmetry by the same binomial coefficient.
The forward sum isolates the desired entry and the reflected sum gives
its expansion in terms of entries near the top.
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Extract the entry at distance `b` from the top using the reflected row identities. -/
theorem formula (T : ℕ → G) (a b n : ℕ) (hb : b ≤ n) (ha : a < 2 * b)
    (ht : ∀ s, n < s → T s = 0) (hz : ∀ u ≤ n, n - b + 2 * u < a → T (n - u) = 0)
    (hs : Symmetric T a b n) :
    T (n - b) = ∑ u : Fin (a / 2 + 1),
      ((b - u.val - 1).choose (a - 2 * u.val) : ZMod 2) • T (n - u.val) := by
  let k := n + a
  have hk : n + a < 2 ^ k := Nat.lt_two_pow_self
  let m := n - b
  let w := 2 ^ k - 1 - m
  rw [← inverse T k n m (Nat.sub_le n b) (by omega),
      ← reflect T k a b n hb ha hk hz,
      ← expand T n w m (fun r => m - r) ht,
      ← expand T n w m (fun r => 2 * n - a + r) ht]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm := Finset.mem_range.mp hr
  have hidx : 2 * n + (n - b) - a - (m - r) = 2 * n - a + r := by
    unfold m at hrm ⊢
    omega
  rw [hs (m - r) (Nat.sub_le m r), hidx]

end HigherToposTheory.WielandTower.Extract
