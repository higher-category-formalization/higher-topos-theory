module

public import HigherToposTheory.Chapter7.WielandCartanScalar
import all HigherToposTheory.Chapter7.WielandCartanScalar

/-!
# Convolution of Cartan coefficients

On a tensor product the inner square index splits as a sum of the indices
on the two factors. Multiplication of their homogeneous polynomials records
precisely these splittings.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open Polynomial

local notation "F" => ZMod 2

/-- Evaluation turns the bounded convolution into polynomial multiplication. -/
theorem cartanEval_conv (h l : ℕ) (c e : ℕ → F) (A B : Polynomial F) :
    cartanEval (h + l) (cartanConv h l c e) A B =
      cartanEval h c A B * cartanEval l e A B := by
  unfold cartanEval cartanConv
  rw [Finset.mul_sum]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  -- For fixed j the only contributing indices are q = i + j with i ≤ h.
  symm
  refine Finset.sum_of_injOn (fun i => i + j) (add_left_injective j).injOn ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (show i + j < h + l + 1 by omega)
  · intro q _ hq
    have hout : ¬ (j ≤ q ∧ q - j ≤ h) := by
      intro hq'
      exact hq ⟨q - j, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hq'.1⟩
    rw [ite_eq_right hout, map_zero, zero_mul, zero_mul]
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [Nat.add_sub_cancel, ite_eq_left (by omega), map_mul,
      show h + l - (i + j) = h - i + (l - j) by omega, pow_add, pow_add]
    ac_rfl

/-- The Bullett–MacDonald substitution identity is stable under convolution. -/
theorem CartanSubst.conv {h l : ℕ} {c e : ℕ → F} (hc : CartanSubst h c)
    (he : CartanSubst l e) : CartanSubst (h + l) (cartanConv h l c e) := by
  unfold CartanSubst at *
  rw [cartanEval_conv, cartanEval_conv, hc, he]

end HigherToposTheory.WielandUnstableSquares
