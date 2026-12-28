module

public import HigherToposTheory.Chapter7.WielandHalf
import all HigherToposTheory.Chapter7.WielandHalf

/-!
# Halving the integral Alexander–Whitney differential

For the first-square Cartan formula in the Wieland tower (HTT Warning 7.2.2.31),
the two integral coboundaries are even. This removes the carry before reduction
modulo two, where the sign in the Leibniz rule disappears.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Halve the signed product differential when both coboundaries vanish modulo two. -/
theorem halfBit_leibniz (p : ℕ) (u v a b : ℤ) (hu : (u : ZMod 2) = 0)
    (hv : (v : ZMod 2) = 0) :
    halfBit (u * b + (-1 : ℤ) ^ p * (a * v)) =
      halfBit u * (b : ZMod 2) + (a : ZMod 2) * halfBit v := by
  rw [halfBit_add, Int.cast_mul, hu, zero_mul, zero_mul, add_zero]
  have du : 2 ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hu
  have dv : 2 ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv
  unfold halfBit
  rw [← mul_assoc, Int.mul_ediv_assoc' b du, Int.mul_ediv_assoc _ dv]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ZMod.neg_eq_self_mod_two, one_pow, one_mul]

/-- The canonical integer representatives of bits preserve multiplication. -/
theorem bitLift_mul (x y : ZMod 2) :
    ((x * y).val : ℤ) = (x.val : ℤ) * (y.val : ℤ) := by
  have h : x.val * y.val < 2 := by
    have hy : y.val ≤ 1 := Nat.le_of_lt_succ y.val_lt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left x.val hy) (by simpa using x.val_lt)
  rw [ZMod.val_mul_of_lt h, Nat.cast_mul]

end HigherToposTheory.WielandTower
