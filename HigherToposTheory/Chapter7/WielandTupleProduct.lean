module

public import Mathlib.Algebra.Polynomial.Coeff
public import HigherToposTheory.Chapter7.WielandTupleSquares
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Two-step paths in the Wieland tuple action

For the Adem relations in the prime-two approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
we compare the two substitutions before grouping middle tuples by mass.
Each coordinate can stay fixed or increase by one at each step. Only a total
increase of one gives two choices, whose weights combine by Frobenius.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open Polynomial
local notation "P" => Polynomial (ZMod 2)

private def middles (a c : ℕ) : Finset ℕ :=
  {b ∈ ({a, a + 1} : Finset ℕ) | c = b ∨ c = b + 1}

private theorem mem_middles (a b c : ℕ) :
    b ∈ middles a c ↔ (b = a ∨ b = a + 1) ∧ (c = b ∨ c = b + 1) := by
  simp [middles]

private theorem coordinate_identity (a c : ℕ) :
    ∑ b ∈ middles a c, ((X : P) * (1 + X)) ^ (2 ^ c - 2 ^ b) * (1 : P) ^ (2 ^ b - 2 ^ a) =
    ∑ b ∈ middles a c, (1 + (X : P)) ^ (2 ^ c - 2 ^ b) * (X ^ 2) ^ (2 ^ b - 2 ^ a) := by
  have step (k : ℕ) : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
  by_cases h : c = a + 1
  · subst c
    have both : middles a (a + 1) = {a, a + 1} := by
      ext b
      simp only [mem_middles, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [both, Finset.sum_pair (by omega), Finset.sum_pair (by omega)]
    simp only [step, Nat.sub_self, pow_zero, one_pow, mul_one, one_mul]
    rw [← one_pow (2 ^ a) (M := P), ← add_pow_char_pow _ _ 2, ← add_pow_char_pow _ _ 2]
    ring
  apply Finset.sum_congr rfl
  intro b hb
  rw [mem_middles] at hb
  rcases show (b = a ∧ c = a) ∨ (b = a + 1 ∧ c = a + 1 + 1) by omega with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · rw [step, step, one_pow, mul_one, mul_pow, pow_succ, Nat.mul_comm, pow_mul, mul_comm]

/-- Middle tuples of two successive steps from `x` to `z`. -/
abbrev Paths {n : ℕ} (x z : Fin n → ℕ) :=
  {y : Fin n → ℕ // Reaches x y ∧ Reaches y z}

private theorem mem_paths {n : ℕ} (x z y : Fin n → ℕ) :
    y ∈ Fintype.piFinset (fun i ↦ middles (x i) (z i)) ↔ Reaches x y ∧ Reaches y z := by
  simp only [Fintype.mem_piFinset, mem_middles, forall_and, Reaches]

@[no_expose] noncomputable instance instFintypePaths {n : ℕ} (x z : Fin n → ℕ) : Fintype (Paths x z) :=
  Fintype.subtype _ (mem_paths x z)

private theorem prod_steps {n : ℕ} {x y : Fin n → ℕ} (h : Reaches x y) (A : P) :
    ∏ i, A ^ (2 ^ y i - 2 ^ x i) = A ^ (mass y - mass x) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_tsub_distrib]
  · rfl
  · intro i _
    exact Nat.pow_le_pow_right (by decide) (h.le i)

private theorem paths_factor {n : ℕ} (x z : Fin n → ℕ) (A B : P) :
    ∑ y : Paths x z, A ^ (mass z - mass y.val) * B ^ (mass y.val - mass x) =
      ∏ i, ∑ b ∈ middles (x i) (z i), A ^ (2 ^ z i - 2 ^ b) * B ^ (2 ^ b - 2 ^ x i) := by
  rw [Finset.prod_univ_sum, Finset.sum_subtype _ (mem_paths x z)]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib, prod_steps y.property.2, prod_steps y.property.1]

/-- The two polynomial substitutions give equal sums over all two-step paths. -/
theorem paths_identity {n : ℕ} (x z : Fin n → ℕ) :
    ∑ y : Paths x z, ((X : P) * (1 + X)) ^ (mass z - mass y.val) * (1 : P) ^ (mass y.val - mass x) =
    ∑ y : Paths x z, (1 + (X : P)) ^ (mass z - mass y.val) * (X ^ 2) ^ (mass y.val - mass x) := by
  rw [paths_factor, paths_factor]
  exact Finset.prod_congr rfl fun i _ ↦ coordinate_identity (x i) (z i)

end HigherToposTheory.WielandUnstableSquares
