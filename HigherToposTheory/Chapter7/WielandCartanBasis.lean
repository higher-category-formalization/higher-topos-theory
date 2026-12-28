module

public import HigherToposTheory.Chapter7.WielandCartanScalar
import all HigherToposTheory.Chapter7.WielandCartanScalar

import Mathlib.Tactic.Ring

/-!
# Triangular coefficients for the Cartan substitution

In the prime-two calculation for HTT Warning 7.2.2.31, the coefficients of
`(A + B)^(h - 3*k) * (A^2 * B)^k` start at index `k` with coefficient one.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The coefficient indexed by the exponent of `B` in the `k`th basis polynomial. -/
def cartanBasis (h k q : ℕ) : F :=
  if k ≤ q then ((h - 3 * k).choose (q - k) : F) else 0

open Polynomial

private theorem cartanEval_basis {h k : ℕ} (hk : 3 * k ≤ h) (A B : Polynomial F) :
    cartanEval h (cartanBasis h k) A B = (A + B) ^ (h - 3 * k) * (A ^ 2 * B) ^ k := by
  rw [cartanEval, add_comm A B, add_pow, Finset.sum_mul]
  symm
  refine Finset.sum_of_injOn (fun i => i + k) (fun _ _ _ _ e => Nat.add_right_cancel e)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
    omega
  · intro q _ hq
    by_cases hqk : k ≤ q
    · have hlt : h - 3 * k < q - k := by
        by_contra! hn
        exact hq ⟨q - k, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hqk⟩
      simp [cartanBasis, hqk, Nat.choose_eq_zero_of_lt hlt]
    · simp [cartanBasis, hqk]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [cartanBasis, ite_eq_left (by omega), Nat.add_sub_cancel, map_natCast,
      show h - (i + k) = h - 3 * k - i + 2 * k by omega, pow_add, pow_add, mul_pow, pow_mul]
    ring

/-- Each basis polynomial satisfies the Cartan substitution since both
`A + B` and `A^2 * B` agree under the two substitutions. -/
theorem cartanBasis_subst {h k : ℕ} (hk : 3 * k ≤ h) :
    CartanSubst h (cartanBasis h k) := by
  rw [CartanSubst, cartanEval_basis hk, cartanEval_basis hk]
  congr 2 <;> ring

end HigherToposTheory.WielandUnstableSquares
