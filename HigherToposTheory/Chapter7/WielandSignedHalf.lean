module

public import HigherToposTheory.Chapter7.WielandHalf
import all HigherToposTheory.Chapter7.WielandHalf
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Halving the signed self-cup differential

For the first-index Adem relation in the Wieland tower (HTT Warning 7.2.2.31),
the two coboundary terms are doubled. The overlap term contributes after
halving exactly when the right index is even.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Factor out the common two before reducing the signs modulo two. -/
theorem halfBit_signed (b : ℕ) (u v w : ℤ) :
    halfBit (2 * u + (-1 : ℤ) ^ b * (2 * v) - (if Even b then 2 else 0) * w) =
      (u : ZMod 2) + (v : ZMod 2) + (if Even b then (w : ZMod 2) else 0) := by
  rw [mul_left_comm ((-1 : ℤ) ^ b), ← mul_add, ite_mul, zero_mul,
    ← mul_ite_zero, ← mul_sub, halfBit, Int.mul_ediv_cancel_left _ (by decide)]
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, apply_ite Int.cast]

/-- The coefficient of the single summand in the Adem relation for Sq¹ Sqᵇ. -/
theorem firstAdem_coefficient {b : ℕ} (hb : 0 < b) :
    ((Nat.choose (b - 1) 1 : ℕ) : ZMod 2) = if Even b then 1 else 0 := by
  simp only [Nat.choose_one_right, Nat.even_iff]
  split
  · exact ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (by omega))

end HigherToposTheory.WielandTower
