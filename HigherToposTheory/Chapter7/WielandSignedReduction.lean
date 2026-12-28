module

public import HigherToposTheory.Chapter7.WielandSignedCup

/-!
# Reduction of signed cup products

For the integral lift of the first-square calculation in HTT Warning 7.2.2.31,
doubling either input doubles the product, and reduction modulo two forgets
the shuffle sign.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {p q k N : ℕ} (h : p + q = N + k) {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ℤ) (b : (⦋q⦌ ⟶ m) → ℤ) (β : ⦋N⦌ ⟶ m)

/-- The signed product lifts the simplicial cup-$k$ product. -/
theorem signedCup_mod_two :
    (signedCup h a b β : ZMod 2) =
      cupKFun h (fun x => (a x : ZMod 2)) (fun x => (b x : ZMod 2)) β := by
  unfold signedCup cupKFun
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · simp only [faceSign, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ZMod.neg_eq_self_mod_two, one_pow, one_mul]
  · exact Int.cast_zero

/-- A factor of two in the even face can be taken outside the product. -/
theorem signedCup_two_left :
    signedCup h (fun x => 2 * a x) b β = 2 * signedCup h a b β := by
  unfold signedCup
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · rw [mul_assoc 2, mul_left_comm _ 2]
  · exact (mul_zero _).symm

/-- A factor of two in the odd face can be taken outside the product. -/
theorem signedCup_two_right :
    signedCup h a (fun x => 2 * b x) β = 2 * signedCup h a b β := by
  unfold signedCup
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · rw [mul_left_comm (a _) 2, mul_left_comm _ 2]
  · exact (mul_zero _).symm

end HigherToposTheory.WielandTower
