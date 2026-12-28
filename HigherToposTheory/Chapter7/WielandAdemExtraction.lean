module

public import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Extracting the mod-two Adem relation

The two Bullett–MacDonald substitutions in `WielandPolynomialSquares` also
apply to coefficients of composites on a fixed pair of input and output
basis vectors. Only the sum of the square indices needs to be fixed.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open Polynomial

/-- For total increment `a + b`, let `c q` be the coefficient with inner square
index `q`. Equality after the two substitutions implies the Adem relation. -/
theorem adem_of_substitution (c : ℕ → ZMod 2) (a b : ℕ) (hab : a < 2 * b)
    (h : ∑ q ∈ Finset.range (a + b + 1),
        C (c q) * (X * (1 + X)) ^ (a + b - q) * 1 ^ q =
      ∑ q ∈ Finset.range (a + b + 1),
        C (c q) * (1 + X) ^ (a + b - q) * (X ^ 2) ^ q) :
    c b = ∑ j : Fin (a / 2 + 1),
      ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) * c j.val := by
  have hw := congrArg (fun p : Polynomial (ZMod 2) =>
    (p * (1 + X) ^ (2 ^ (a + 1) - a - 1)).coeff a) h
  simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc (C _), coeff_C_mul] at hw
  rw [Finset.sum_eq_single b] at hw
  · rw [left_weight a b b (by omega), ite_eq_left rfl, mul_one] at hw
    refine hw.trans ?_
    rw [← Finset.sum_range (f := fun q =>
      ((b - q - 1).choose (a - 2 * q) : ZMod 2) * c q)]
    rw [← Finset.sum_subset (Finset.range_mono (show a / 2 + 1 ≤ a + b + 1 by omega))]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.mem_range.mp hq
      rw [right_weight a b q hab, ite_eq_left (by omega), mul_comm]
    · intro q _ hq
      simp only [Finset.mem_range] at hq
      rw [right_weight a b q hab, ite_eq_right (by omega), mul_zero]
  · intro q hq hne
    rw [left_weight a b q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)), ite_eq_right hne, mul_zero]
  · simp

end HigherToposTheory.WielandUnstableSquares
