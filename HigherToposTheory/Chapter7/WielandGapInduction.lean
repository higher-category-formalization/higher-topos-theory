module

public import HigherToposTheory.Chapter7.WielandPairProfile
import HigherToposTheory.Chapter7.WielandPairBasics
import HigherToposTheory.Chapter7.WielandTriangleRows
import HigherToposTheory.Chapter7.WielandGapTwo

/-!
# Vanishing on pair profiles

For HTT Warning 7.2.2.31, the triangle on vertices `a`, `a + 2`, `b + 1`
reduces the gap between the two positions by one.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Vanishing on the pair at positions zero and two forces vanishing on every
pair of distinct positions in increasing order. -/
theorem RowTest.pair_zero {n : ℕ} {F : (Fin (n + 2) → ZMod 2) → ZMod 2}
    (h : RowTest F) (hz : F (pairProfile 0 2) = 0) (a b : ℕ)
    (hab : a < b) (hb : b < n + 2) : F (pairProfile a b) = 0 := by
  generalize hg : b - a = k
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases h₁ : b = a + 1
    · subst b
      exact h.adjacent a hb
    have h₂ := (h.gap_two a (by omega)).trans hz
    by_cases he : b = a + 2
    · subst b
      exact h₂
    have ht := h.triangle a (a + 2) (b + 1) (by omega) (by omega) (by omega)
    change F (pairProfile (a + 1) b) + F (pairProfile a b) + F (pairProfile a (a + 2)) = 0 at ht
    rwa [ih (a + 1) (by omega) (by omega), h₂, zero_add, add_zero] at ht

end HigherToposTheory.WielandTower
