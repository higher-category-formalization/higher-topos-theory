module

public import HigherToposTheory.Chapter7.WielandPolynomialSquares
public import HigherToposTheory.Chapter7.WielandTupleSquares
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas

/-!
# Identifying the variables of the tuple detector

For the prime-two approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
identifying all labelled variables sends every tuple of mass `d` to the same
monomial of degree `d`. We check compatibility with squares by counting the
subsets of exponents that double.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

open Finset Polynomial
open scoped Classical

local notation "F" => ZMod 2

variable {n d : ℕ}

private lemma subset_weight_sum (x : Level n d) (k : ℕ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset with k = ∑ i ∈ s, 2 ^ x.val i,
      (1 : F)) = (d.choose k : F) := by
  have h : (1 + X : F[X]) ^ d = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      X ^ (∑ i ∈ s, 2 ^ x.val i) := by
    calc
      _ = ∏ i, (1 + X : F[X]) ^ (2 ^ x.val i) := by
        rw [prod_pow_eq_pow_sum, show (∑ i, 2 ^ x.val i) = d from x.property]
      _ = ∏ i, (1 + (X : F[X]) ^ (2 ^ x.val i)) := by
        simp only [add_pow_char_pow, one_pow]
      _ = _ := by rw [prod_one_add]; simp only [prod_pow_eq_pow_sum]
  rw [← coeff_one_add_X_pow, h, finsetSum_coeff, sum_filter]
  simp only [coeff_X_pow]

private def raisedTuple (v : Fin n → ℕ) (s : Finset (Fin n)) : Fin n → ℕ :=
  fun i => if i ∈ s then v i + 1 else v i

private lemma mass_raisedTuple (v : Fin n → ℕ) (s : Finset (Fin n)) :
    mass (raisedTuple v s) = mass v + ∑ i ∈ s, 2 ^ v i := by
  rw [← show univ.filter (· ∈ s) = s by ext; simp, sum_filter, mass, mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [raisedTuple, hi, pow_succ, mul_two]

private lemma reachable_sum (x : Level n d) (k : ℕ) :
    (∑ y : Level n (d + k), if Reaches x.val y.val then (1 : F) else 0) =
      (d.choose k : F) := by
  rw [← subset_weight_sum x k, ← sum_filter]
  symm
  refine sum_bij (fun s hs => (⟨raisedTuple x.val s, ?_⟩ : Level n (d + k)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rw [mass_raisedTuple, x.property, (mem_filter.mp hs).2]
  · intro s _
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_cases hi : i ∈ s <;> simp [raisedTuple, hi]
  · intro s _ t _ h
    ext i
    have hi := congrFun (congrArg Subtype.val h) i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [raisedTuple, hs, ht] at hi ⊢
  · intro y hy
    let s := univ.filter fun i => y.val i = x.val i + 1
    have e : raisedTuple x.val s = y.val := by
      funext i
      rcases (mem_filter.mp hy).2 i with hi | hi <;> simp [raisedTuple, s, hi]
    refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, Subtype.ext e⟩
    apply Nat.add_left_cancel (n := d)
    rw [← y.property, ← e, mass_raisedTuple, x.property]

private lemma tuple_sq_sum (k d : ℕ) (f : Level n d → F) :
    (∑ y : Level n (d + k), (tupleAction n).sq k d f y) =
      (d.choose k : F) * ∑ x, f x := by
  refine (sum_congr rfl (fun y _ => tuple_sq_apply k d f y)).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← reachable_sum x k, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

/-- Identifying all variables adds the coefficients in each degree. -/
noncomputable def tupleAugmentation (n : ℕ) (h : (tupleAction n).Adem) :
    UnstableModule.Hom ⟨tupleAction n, h⟩ polynomialModule where
  map d := {
    toFun f := ∑ x : Level n d, f x
    map_add' f g := sum_add_distrib
    map_smul' c f := by exact (mul_sum univ f c).symm
  }
  comm_sq k d f := by exact tuple_sq_sum k d f

/-- The initial level consists of the zero tuple, so its constant function
of value one represents the product of the labelled variables. -/
theorem tuple_start_sq_sum (n k : ℕ) :
    (∑ y : Level n (n + k), (tupleAction n).sq k n (fun _ => 1) y) =
      (n.choose k : F) := by
  let z : Level n n := ⟨0, by simp [mass]⟩
  rw [tuple_sq_sum, sum_eq_single_of_mem z (mem_univ _), mul_one]
  intro x _ hx
  have hlt : z.val < x.val :=
    lt_of_le_of_ne (fun i => Nat.zero_le _) (fun e => hx (Subtype.ext e.symm))
  have h := mass_strictMono hlt
  rw [z.property, x.property] at h
  exact (lt_irrefl _ h).elim

end HigherToposTheory.WielandUnstableSquares
