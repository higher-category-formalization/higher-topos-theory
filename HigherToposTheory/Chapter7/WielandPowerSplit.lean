module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Splitting a nonpower in the Wieland Adem argument

For the Sullivan approach to HTT Warning 7.2.2.31, the lowest set bit gives a
decomposition whose zero-index term in the Adem relation has coefficient one.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Split a positive nonpower of two into smaller indices for the Adem relation. -/
public theorem power_split {a : ℕ} (hp : 0 < a) (h : ¬ ∃ k : ℕ, a = 2 ^ k) :
    ∃ r s : ℕ, a = r + s ∧ 0 < r ∧ 2 * r ≤ s ∧ ((s - 1).choose r : ZMod 2) = 1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases he : a % 2 = 0
    · have hn : ¬ ∃ k : ℕ, a / 2 = 2 ^ k := by
        rintro ⟨k, hk⟩
        exact h ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩
      obtain ⟨r, s, hrs, hr, hs, hc⟩ := ih (a / 2) (by omega) (by omega) hn
      refine ⟨2 * r, 2 * s, by omega, by omega, by omega, ?_⟩
      -- Doubling appends a zero to the lower index, so the low digit contributes one.
      have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p := 2) (n := 2 * s - 1) (k := 2 * r)
      rw [show 2 * r % 2 = 0 by omega, Nat.choose_zero_right, one_mul,
        show (2 * s - 1) / 2 = s - 1 by omega, show 2 * r / 2 = r by omega] at hl
      exact (ZMod.natCast_eq_natCast_iff _ _ 2 |>.mpr hl).trans hc
    · have ha : a ≠ 1 := fun ha => h ⟨0, ha⟩
      refine ⟨1, a - 1, by omega, by omega, by omega, ?_⟩
      rw [Nat.choose_one_right, ← Nat.cast_one (R := ZMod 2), ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega

end HigherToposTheory.WielandTower
