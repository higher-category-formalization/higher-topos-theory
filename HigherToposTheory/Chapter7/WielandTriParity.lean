module

public import HigherToposTheory.Chapter7.WielandUniversalAdem

/-!
# The leading coefficient in the left-two Adem relation

When `n = b + r + 2`, eliminating the two preceding entries from the
triangular sum leaves a coefficient of the top entry independent of `r`.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Pascal's rule reduces the coefficient of the top entry to the Adem coefficient. -/
theorem tri_parity (b r : ℕ) (hb : 2 ≤ b) :
    ((b + r + 2).choose 2 : ZMod 2) +
      ((r + 1 : ℕ) : ZMod 2) * (((b + r + 2 : ℕ) : ZMod 2) + (r : ZMod 2)) +
      (r.choose 2 : ZMod 2) = ((b - 1).choose 2 : ZMod 2) := by
  have pascal (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
  induction r with
  | zero =>
    rw [show b + 0 + 2 = b - 1 + 1 + 1 + 1 by omega, pascal, pascal, pascal,
      Nat.choose_eq_zero_of_lt (by decide : 0 < 2)]
    push_cast
    grind
  | succ r ih =>
    rw [show b + r.succ + 2 = b + r + 2 + 1 by omega, pascal, pascal r]
    push_cast at ih ⊢
    grind

end HigherToposTheory.WielandTower
