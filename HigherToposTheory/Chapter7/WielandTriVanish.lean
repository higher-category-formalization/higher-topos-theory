module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# Vanishing of nested squares at the upper end of the triangular sums
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialEilenbergMacLane SimplicialSteenrod

/-- Cup indices above the input degree are outside the support of the sequence. -/
theorem triEntry_above (M : SquareAction) (b n : ℕ) (x : M.grade n) :
    ∀ s, n < s → triEntry M b n x s = 0 := by
  intro s hs
  simp [triEntry, hs.not_ge]

/-- At cup index `n`, the outer square has index `b + 2` and acts in degree `n`. -/
theorem triEntry_top_zero (M : SquareAction) (b n : ℕ) (x : M.grade n) (h : n < b + 2) :
    triEntry M b n x n = 0 := by
  unfold triEntry
  rw [dite_eq_left (by omega)]
  suffices ∀ d (e : n + (n - n) + (b + 2 - (n - n)) = d),
      M.composite (b + 2 - (n - n)) (n - n) n d e x = 0 from this _ _
  intro d e
  subst d
  exact M.unstable (by omega) _

end HigherToposTheory.WielandTower
