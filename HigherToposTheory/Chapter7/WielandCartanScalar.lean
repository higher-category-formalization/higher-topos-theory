module

public import HigherToposTheory.Chapter7.WielandAdemExtraction

/-!
# Scalar coefficients for the Cartan tensor

Fix the total increment `h` of two successive squares and index their coefficients
by the inner increment. Only indices from `0` to `h` enter the Adem relations.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open Polynomial

local notation "F" => ZMod 2

/-- The mod-two Adem relations in total degree `h`. -/
def CartanRel (h : ℕ) (c : ℕ → F) : Prop :=
  ∀ a b : ℕ, a + b = h → a < 2 * b →
    c b = ∑ j : Fin (a / 2 + 1),
      ((b - j.val - 1).choose (a - 2 * j.val) : F) * c j.val

/-- Evaluate the homogeneous polynomial recording the two increments. -/
noncomputable def cartanEval (h : ℕ) (c : ℕ → F) (A B : Polynomial F) :=
  ∑ q ∈ Finset.range (h + 1), C (c q) * A ^ (h - q) * B ^ q

/-- The Bullett–MacDonald substitution identity for the coefficient sequence. -/
def CartanSubst (h : ℕ) (c : ℕ → F) : Prop :=
  cartanEval h c (X * (1 + X)) 1 = cartanEval h c (1 + X) (X ^ 2)

/-- Convolution of the two coefficient sequences restricted to their degree ranges. -/
def cartanConv (h l : ℕ) (c e : ℕ → F) (q : ℕ) : F :=
  ∑ j ∈ Finset.range (l + 1), if j ≤ q ∧ q - j ≤ h then c (q - j) * e j else 0

/-- Extract all Adem relations of the given total degree from a single identity. -/
theorem CartanSubst.rel {h : ℕ} {c : ℕ → F} (hs : CartanSubst h c) : CartanRel h c := by
  intro a b hab hlt
  subst h
  exact adem_of_substitution c a b hlt hs

variable {h : ℕ} {c e : ℕ → F}

theorem CartanSubst.add (hc : CartanSubst h c) (he : CartanSubst h e) :
    CartanSubst h (c + e) := by
  unfold CartanSubst cartanEval at *
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hc, he]

theorem CartanSubst.sub (hc : CartanSubst h c) (he : CartanSubst h e) :
    CartanSubst h (c - e) := by
  unfold CartanSubst cartanEval at *
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hc, he]

theorem CartanSubst.smul (hc : CartanSubst h c) (r : F) :
    CartanSubst h (r • c) := by
  unfold CartanSubst cartanEval at *
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc] using
    congrArg (C r * ·) hc

theorem CartanRel.add (hc : CartanRel h c) (he : CartanRel h e) :
    CartanRel h (c + e) := by
  intro a b hab hlt
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc a b hab hlt, he a b hab hlt]

theorem CartanRel.sub (hc : CartanRel h c) (he : CartanRel h e) :
    CartanRel h (c - e) := by
  intro a b hab hlt
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hc a b hab hlt, he a b hab hlt]

theorem CartanRel.smul (hc : CartanRel h c) (r : F) : CartanRel h (r • c) := by
  intro a b hab hlt
  simp only [Pi.smul_apply, smul_eq_mul, hc a b hab hlt, Finset.mul_sum, mul_left_comm r]

/-- Beyond the first third, the Adem relation expresses each coefficient in terms
of strictly earlier ones. The sequence is unrestricted above the total degree. -/
theorem CartanRel.ext (hc : CartanRel h c) (he : CartanRel h e)
    (hce : ∀ q, q ≤ h / 3 → c q = e q) : ∀ q, q ≤ h → c q = e q := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases hsmall : q ≤ h / 3
    · exact hce q hsmall
    have hsum : h - q + q = h := by omega
    have hlt : h - q < 2 * q := by omega
    rw [hc _ _ hsum hlt, he _ _ hsum hlt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j.val (by omega) (by omega)]

end HigherToposTheory.WielandUnstableSquares
