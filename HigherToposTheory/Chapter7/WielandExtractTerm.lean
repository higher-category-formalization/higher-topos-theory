module

public import HigherToposTheory.Chapter7.WielandExtractBase
import HigherToposTheory.Chapter7.WielandExtractHigh
import HigherToposTheory.Chapter7.WielandExtractLucas

/-!
# A single term in the reflected triangular sum
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- On the support of the reflected row, the upper binomial index differs
from the desired index by a power of two larger than the lower index. -/
theorem term
    (T : ℕ → G) (k a b n u : ℕ) (hb : b ≤ n) (ha : a < 2 * b)
    (hk : n + a < 2 ^ k) (hu : u ≤ n) (hz : n - b + 2 * u < a → T (n - u) = 0) :
    coeff (2 ^ k - 1 - (n - b)) (n - b) (fun r => 2 * n - a + r) (n - u) • T (n - u) =
      if u ≤ a / 2 then ((b - u - 1).choose (a - 2 * u) : ZMod 2) • T (n - u) else 0 := by
  by_cases h : a ≤ n - b + 2 * u
  · rw [high _ a n (n - b) u hu (by omega) h]
    by_cases h₂ : 2 * u ≤ a
    · have hw : 2 ^ k - 1 - (n - b) + (n - u) = 2 ^ k + (b - u - 1) := by omega
      rw [ite_eq_left h₂, ite_eq_left (show u ≤ a / 2 by omega), hw,
        shift k (a - 2 * u) (b - u - 1) (by omega)]
    · rw [ite_eq_right h₂, ite_eq_right (show ¬ u ≤ a / 2 by omega), zero_smul]
  · simp [hz (by omega)]

end HigherToposTheory.WielandTower.Extract
