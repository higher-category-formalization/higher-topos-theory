module

public import HigherToposTheory.Chapter7.WielandExtractBase

/-!
# Support of the square entries in the reflected triangular sums
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- Cup indices above the input degree lie outside the support of the entries. -/
theorem above (M : SquareAction) (a b n : ℕ) (x : M.grade n) :
    ∀ s, n < s → entry M a b n x s = 0 := by
  intro s hs
  simp [entry, hs.not_ge]

/-- At cup index `n - u`, the outer square vanishes if its index `b + a - u`
exceeds the intermediate degree `n + u`. -/
theorem unstable (M : SquareAction) (a b n : ℕ) (x : M.grade n) :
    ∀ u ≤ n, n - b + 2 * u < a → entry M a b n x (n - u) = 0 := by
  intro u hu h
  unfold entry
  rw [dite_eq_left (by omega)]
  suffices ∀ d (e : n + u + (b + a - u) = d),
      M.composite (b + a - u) u n d e x = 0 by
    simpa only [Nat.sub_sub_self hu] using this (n + b + a) (by omega)
  intro d e
  subst d
  exact M.unstable (by omega) _

end HigherToposTheory.WielandTower.Extract
