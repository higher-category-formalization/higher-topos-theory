module

public import HigherToposTheory.Chapter7.WielandExtractBase

/-!
# The pointwise Adem relation in cup indices

For the symmetric sums in the Sullivan argument for HTT Warning 7.2.2.31,
the inner square of index `u` occurs at cup index `n - u`.
-/

public section

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

/-- Both the leading square and all summands lie in the range of `entry`
when `b ≤ n` and `a < 2 * b`. -/
theorem entry_iff (M : SquareAction) (a b n : ℕ) (x : M.grade n) (hb : b ≤ n) (ha : a < 2 * b) :
    M.AdemAt a b n x ↔ entry M a b n x (n - b) =
      ∑ u : Fin (a / 2 + 1), ((b - u.val - 1).choose (a - 2 * u.val) : ZMod 2) •
        entry M a b n x (n - u.val) := by
  have atIndex (u : ℕ) (hu : u ≤ b) :
      entry M a b n x (n - u) =
        M.composite (a + b - u) u n (n + b + a) (by omega) x := by
    unfold entry
    rw [dite_eq_left (by omega)]
    simp only [Nat.sub_sub_self (hu.trans hb), Nat.add_comm b a]
  unfold SquareAction.AdemAt
  rw [atIndex b le_rfl]
  simp only [Nat.add_sub_cancel]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [atIndex u.val (by omega)]

end HigherToposTheory.WielandTower.Extract
