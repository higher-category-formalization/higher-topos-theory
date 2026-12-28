module

public import HigherToposTheory.Chapter7.WielandUnstableSquares

/-!
# Index bounds for three successive squares

In the reduction to powers of two for
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the outer index after two Adem expansions dominates twice the sum of the
remaining indices. Thus one more expansion of the tail suffices.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Expanding the pair with indices `s, b` allows a second expansion at
`r, s + b - j`. Its terms have tail sum `k + j` at most half of `a`. -/
theorem triple_bounds {r s a b j k : ℕ} (hrs : a = r + s) (hab : a < 2 * b)
    (hj : 2 * j ≤ s) (hk : 2 * k ≤ r) :
    r < 2 * (s + b - j) ∧ 2 * (k + j) ≤ a ∧ 2 * (k + j) ≤ a + b - j - k ∧
      a + b - j - k = r + (s + b - j) - k := by
  have hm : 2 * (k + j) ≤ a := by
    rw [hrs, Nat.mul_add]
    exact Nat.add_le_add hk hj
  exact ⟨by omega, hm, by omega, by omega⟩

/-- Each term from expanding an inadmissible tail is admissible and has
the same total degree as the original tail. -/
theorem tail_bounds {k j l : ℕ} (h : k < 2 * j) (hl : 2 * l ≤ k) :
    2 * l ≤ k + j - l ∧ k + j - l + l = k + j :=
  ⟨by omega, Nat.sub_add_cancel (by omega)⟩

end HigherToposTheory.WielandTower
