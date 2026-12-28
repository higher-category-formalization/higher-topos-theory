module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Odd left indices in the Adem relations

For the universal tests in the argument for HTT Warning 7.2.2.31, applying
the first square to an even-index relation changes each coefficient by
the parity of the outer square's index minus one.
-/

public section

namespace HigherToposTheory.WielandTower

/-- In characteristic two, the factor `2 * r + 1` in the binomial recurrence is one. -/
theorem odd_choose (u r : ℕ) :
    ((u.choose (2 * r + 1) : ℕ) : ZMod 2) = (u : ZMod 2) * (u.choose (2 * r) : ZMod 2) := by
  by_cases h : 2 * r ≤ u
  · have key : u.choose (2 * r + 1) * (2 * r + 1) = u.choose (2 * r) * (u - 2 * r) := by
      cases u with
      | zero => simp
      | succ n =>
        rw [← Nat.add_one_mul_choose_eq, mul_comm, Nat.choose_mul_succ_eq]
    have e := congrArg (Nat.cast : ℕ → ZMod 2) key
    rw [mul_comm (u : ZMod 2)]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h,
      ZMod.natCast_self, zero_mul, zero_add, mul_one, sub_zero] using e
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The scalar contributed by the first square gives the next Adem coefficient. -/
theorem odd_coefficient {a b j : ℕ} (ha : Even a) (hj : 2 * j ≤ a) (hb : j < b) :
    (((b - j - 1).choose (a + 1 - 2 * j) : ℕ) : ZMod 2) =
      ((b - j - 1).choose (a - 2 * j) : ZMod 2) * ((a + b - j - 1 : ℕ) : ZMod 2) := by
  obtain ⟨k, rfl⟩ := ha
  rw [show k + k + 1 - 2 * j = 2 * (k - j) + 1 by omega,
    show k + k - 2 * j = 2 * (k - j) by omega, odd_choose,
    show k + k + b - j - 1 = 2 * k + (b - j - 1) by omega,
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, mul_comm]

end HigherToposTheory.WielandTower
