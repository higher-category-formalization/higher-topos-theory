module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# The left-two Adem relation in cup indices

For the Sullivan argument in HTT Warning 7.2.2.31, express the two summands
on the right of the relation in the order used by the symmetric sums.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod WielandUnstableSquares

/-- The inner squares of indices `b`, `1` and `0` have cup indices
`n - b`, `n - 1` and `n`, respectively. -/
theorem triEntry_iff (M : SquareAction) (b n : ℕ) (x : M.grade n) (hb : 2 ≤ b) (hn : b ≤ n) :
    M.AdemAt 2 b n x ↔
      triEntry M b n x (n - b) = triEntry M b n x (n - 1) +
        ((b - 1).choose 2 : ZMod 2) • triEntry M b n x n := by
  unfold SquareAction.AdemAt triEntry
  rw [Fin.sum_univ_two, dite_eq_left (by omega), dite_eq_left (by omega),
    dite_eq_left (by omega)]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceMul,
    Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, Nat.sub_self,
    Nat.sub_sub_self hn, Nat.sub_sub_self (show 1 ≤ n by omega),
    show b + 2 - b = 2 by omega, Nat.add_comm 2 b]
  rw [add_comm (_ • _)]
  rfl

end HigherToposTheory.WielandTower
