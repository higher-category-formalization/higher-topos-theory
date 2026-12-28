module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Alternating face sums for the integral lift

The comparison of the first Steenrod square with the connecting operation
uses the even and odd face sums separately before reduction modulo two.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Separate an integral alternating sum into its even and odd terms. -/
theorem alt_eq_even_sub_odd {N : ℕ} (v : Fin N → ℤ) :
    (∑ i, ((-1 : ℤ) ^ i.val) • v i) =
      (∑ i with i.val % 2 = 0, v i) - ∑ i with i.val % 2 = 1, v i := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]

/-- The signs in an alternating sum disappear over `ZMod 2`. -/
theorem alt_mod_two {N : ℕ} (v : Fin N → ZMod 2) :
    (∑ i, ((-1 : ℤ) ^ i.val) • v i) = ∑ i, v i :=
  Finset.sum_congr rfl fun i _ ↦ SimplicialSteenrod.zmod2_neg_one_pow_smul i.val (v i)

end HigherToposTheory.WielandTower
