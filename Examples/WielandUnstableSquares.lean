module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Testing the unstable hypotheses for the rank-one extension problem

This formalizes [Yonoha's example](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905#issuecomment-8124174491)
for the Sullivan input to HTT Warning 7.2.2.31. Only graded vector spaces and
their squares enter the extension problem. In the polynomial part we record a
homogeneous polynomial by its coefficient in the basis `tⁿ`.

The Bullett–MacDonald argument below adapts Émillie de Chanterive (windshower)'s
[exploratory calculation](https://github.com/windshower/higher-topos-theory/blob/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory/ClassifyingSteenrodAction.lean#L2546-L2788)
from the [Wieland handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905#issuecomment-8123983310).
We use only the binomial calculation, independently of any cohomological realization.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The graded action on the full polynomial ring, including degree zero. -/
def polynomial : SquareAction where
  grade _ := F
  sq i n := (n.choose i : F) • LinearMap.id
  sq_zero := by intros; simp
  unstable := by
    intro i n h y
    simp [Nat.choose_eq_zero_of_lt h]

/-- The basis monomial of degree `n`. -/
def monomial (n : ℕ) : polynomial.grade n := (1 : F)

theorem sq_monomial (i n : ℕ) :
    polynomial.sq i n (monomial n) = (n.choose i : F) • monomial (n + i) := rfl

/-- The second factor has one coordinate in degree two and none elsewhere. -/
abbrev Enlarged (n : ℕ) := F × (PLift (n = 2) → F)

def extra (i n : ℕ) : Enlarged n →ₗ[F] F :=
  if h : n = 2 ∧ i = 1 then (LinearMap.proj (PLift.up h.1)).comp (LinearMap.snd _ _ _) else 0

def enlargedSq : ∀ i n : ℕ, Enlarged n →ₗ[F] Enlarged (n + i)
  | 0, _ => LinearMap.id
  | i + 1, n =>
    ((n.choose (i + 1) : F) • LinearMap.fst _ _ _ + extra (i + 1) n).prod 0

/-- The weak action adjoining a degree-two generator whose first square is `t³`. -/
def enlarged : SquareAction where
  grade := Enlarged
  sq := enlargedSq
  sq_zero _ _ := rfl
  unstable := by
    intro i n h y
    cases i with
    | zero => omega
    | succ i =>
      have hn : ¬ (n = 2 ∧ i = 0) := by omega
      simp [enlargedSq, Nat.choose_eq_zero_of_lt h, extra, hn]

/-- Inclusion of the polynomial summand commutes with all squares. -/
def inclusion : polynomial.Hom enlarged where
  map _ := LinearMap.inl _ _ _
  comm_sq := by
    intro i n y
    cases i with
    | zero => rw [polynomial.sq_zero, enlarged.sq_zero]; rfl
    | succ i =>
      change ((n.choose (i + 1) : F) • (y : F), 0) = enlargedSq (i + 1) n (y, 0)
      simp only [enlargedSq, extra]
      split <;> simp <;> rfl

theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion.map n) :=
  fun _ _ h => congrArg Prod.fst h

def x : enlarged.grade 2 := (0, fun _ => 1)

theorem sq_one_x : enlarged.sq 1 2 x = inclusion.map 3 (monomial 3) := by
  change enlargedSq 1 2 (0, fun _ => 1) = (1, 0)
  simp [enlargedSq, extra]

theorem higher_sq_x (i : ℕ) (h : 2 ≤ i) : enlarged.sq i 2 x = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    change enlargedSq (i + 1) 2 (0, fun _ => 1) = 0
    simp [enlargedSq, extra, show i ≠ 0 by omega]

/-- The image of `x` would have vanishing first square, contradicting the
required image of `t³`. -/
theorem no_extension :
    ¬ ∃ f : enlarged.Hom polynomial, ∀ n y, f.map n (inclusion.map n y) = y := by
  rintro ⟨f, hf⟩
  have e := f.comm_sq 1 2 x
  rw [sq_one_x, hf] at e
  change (1 : F) = (↑(Nat.choose 2 1) : F) • (f.map 2 x : F) at e
  rw [show (↑(Nat.choose 2 1) : F) = 0 by decide, zero_smul] at e
  exact (one_ne_zero (α := F)) e

theorem sq_one_sq_one_x :
    enlarged.sq 1 3 (enlarged.sq 1 2 x) = inclusion.map 4 (monomial 4) := by
  rw [sq_one_x, ← inclusion.comm_sq, sq_monomial, show (↑(Nat.choose 3 1) : F) = 1 by decide,
    one_smul]

theorem enlarged_not_adem : ¬ enlarged.Adem := by
  intro h
  have e := h.sq_one_sq_one 2 x
  rw [sq_one_sq_one_x, ← map_zero (inclusion.map 4)] at e
  exact (one_ne_zero (α := F)) (inclusion_injective 4 e)

/-- Keep a line in every degree and let the only nonzero positive square
carry the degree-one basis vector to the degree-two basis vector. -/
def singleArrow : SquareAction where
  grade _ := F
  sq i n := if i = 0 ∨ i = 1 ∧ n = 1 then LinearMap.id else 0
  sq_zero := by intros; simp
  unstable := by
    intro i n h y
    rw [ite_eq_right (by omega)]
    rfl

private theorem singleArrow_vanish (a b n : ℕ) (h : 2 ≤ a + b) (y : singleArrow.grade n) :
    singleArrow.sq a (n + b) (singleArrow.sq b n y) = 0 := by
  by_cases ha : a = 0 ∨ a = 1 ∧ n + b = 1
  · have hb : ¬ (b = 0 ∨ b = 1 ∧ n = 1) := by omega
    simp [singleArrow, hb, ha]; rfl
  · simp [singleArrow, ha]; rfl

/-- Every composite of total degree at least two vanishes on both sides.
When the left index is zero, the relation reduces to the identity law. -/
theorem singleArrow_adem : singleArrow.Adem := by
  intro a b hab n y
  by_cases ha : a = 0
  · subst a
    simp [SquareAction.sq_zero]
    unfold SquareAction.composite
    simp [SquareAction.sq_zero]
  rw [singleArrow_vanish a b n (by omega)]
  symm
  apply Finset.sum_eq_zero
  intro j _
  have hz : ∀ d (e : n + j.val + (a + b - j.val) = d),
      singleArrow.composite (a + b - j.val) j.val n d e y = 0 := by
    intro d e
    subst d
    exact singleArrow_vanish _ _ _ (by omega) _
  rw [hz, smul_zero]

def repaired : UnstableModule := ⟨singleArrow, singleArrow_adem⟩

theorem repaired_sq_one_ne_zero : repaired.sq 1 1 (1 : F) ≠ 0 :=
  (one_ne_zero (α := F))

open Polynomial

-- Lucas' theorem removes every off-diagonal term in the first specialization.
private lemma choose_zmod2_lucas (n i : ℕ) :
    (n.choose i : F) = ((n % 2).choose (i % 2) : F) * ((n / 2).choose (i / 2) : F) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private lemma complement_choose {L m : ℕ} (hm : 1 ≤ m) (hlt : m < 2 ^ L) :
    ((2 ^ L - 1 - m).choose m : F) = 0 := by
  induction L generalizing m with
  | zero => omega
  | succ L ih =>
    rw [choose_zmod2_lucas, pow_succ]
    rw [pow_succ] at hlt
    by_cases odd : m % 2 = 1
    · rw [show (2 ^ L * 2 - 1 - m) % 2 = 0 by omega, odd, Nat.choose_zero_succ,
        Nat.cast_zero, zero_mul]
    · rw [show (2 ^ L * 2 - 1 - m) / 2 = 2 ^ L - 1 - m / 2 by omega,
        ih (by omega) (by omega), mul_zero]

private lemma coeff_linear_pow (A : Polynomial F) (n k : ℕ) :
    ((1 + X * C A) ^ n).coeff k = C (n.choose k : F) * A ^ k := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, coeff_mul_natCast,
    coeff_mul_C, coeff_X_pow, ite_mul, zero_mul, Finset.sum_ite_eq]
  split
  · simp [mul_comm]
  · rename_i h
    simp only [Finset.mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

-- Extract the homogeneous part of total degree d in the two square indices.
private lemma square_expansion (A B : Polynomial F) (n d : ℕ) :
    ((1 + X * C A + X * C B + X ^ 3 * C (A ^ 2 * B)) ^ n).coeff d =
      ∑ q ∈ Finset.range (d + 1),
        ((n.choose q : F) * ((n + q).choose (d - q) : F)) • (A ^ (d - q) * B ^ q) := by
  have factor : 1 + X * C A + X * C B + X ^ 3 * C (A ^ 2 * B) =
      X * C B * (1 + X * C A) ^ 2 + (1 + X * C A) := by
    rw [add_pow_char _ _ 2, map_mul, map_pow]
    ring
  rw [factor, add_pow, finsetSum_coeff]
  let term (q : ℕ) := ((n.choose q : F) * ((n + q).choose (d - q) : F)) •
    (A ^ (d - q) * B ^ q)
  trans ∑ q ∈ Finset.range (n + 1), if q ≤ d then term q else 0
  · refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_range.mp hq
    rw [coeff_mul_natCast, mul_pow, mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add,
      show 2 * q + (n - q) = n + q by omega,
      mul_assoc, coeff_X_pow_mul']
    split
    · rw [coeff_C_mul, coeff_linear_pow]
      unfold term
      rw [Polynomial.smul_eq_C_mul, map_mul, map_natCast, map_natCast]
      ring
    · rw [zero_mul]
  · trans ∑ q ∈ Finset.range (max n d + 1), if q ≤ d then term q else 0
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun q _ hq => ?_
      simp only [Finset.mem_range] at hq
      simp [term, Nat.choose_eq_zero_of_lt (show n < q by omega)]
    · rw [← Finset.sum_subset (Finset.range_mono (show d + 1 ≤ max n d + 1 by omega))]
      · exact Finset.sum_congr rfl fun q hq => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
      · intro q _ hq
        simp only [Finset.mem_range] at hq
        exact ite_eq_right (by omega)

-- Multiplication by (1 + X)^(2^(a+1) - a - 1) isolates the index b on the left.
private lemma left_weight (a b q : ℕ) (hq : q ≤ a + b) :
    ((X * (1 + X) : Polynomial F) ^ (a + b - q) * 1 ^ q *
      (1 + X) ^ (2 ^ (a + 1) - a - 1)).coeff a = if q = b then 1 else 0 := by
  have hN := Nat.lt_two_pow_self (n := a + 1)
  rw [one_pow, mul_one, mul_pow, mul_assoc, ← pow_add, coeff_X_pow_mul']
  by_cases h : q = b
  · subst q
    simp [coeff_one_add_X_pow]
  rw [ite_eq_right h]
  split
  · rw [coeff_one_add_X_pow,
      show a + b - q + (2 ^ (a + 1) - a - 1) =
        2 ^ (a + 1) - 1 - (a - (a + b - q)) by omega]
    exact complement_choose (by omega) (by omega)
  · rfl

-- On the right the same weight gives the Adem coefficient below the cutoff.
private lemma right_weight (a b q : ℕ) (hab : a < 2 * b) :
    ((1 + X : Polynomial F) ^ (a + b - q) * (X ^ 2) ^ q *
      (1 + X) ^ (2 ^ (a + 1) - a - 1)).coeff a =
      if 2 * q ≤ a then ((b - q - 1).choose (a - 2 * q) : F) else 0 := by
  have hN := Nat.lt_two_pow_self (n := a + 1)
  rw [← pow_mul, mul_comm _ (X ^ (2 * q)), mul_assoc, ← pow_add, coeff_X_pow_mul']
  split
  · rw [show a + b - q + (2 ^ (a + 1) - a - 1) = b - q - 1 + 2 ^ (a + 1) by omega,
      pow_add, add_pow_char_pow _ _ 2, one_pow, mul_add, mul_one, coeff_add,
      mul_comm _ (X ^ (2 ^ (a + 1))), coeff_X_pow_mul', ite_eq_right (by omega),
      add_zero, coeff_one_add_X_pow]
  · rfl

/-- The rank-one mod-two Adem identity, including the identity square at a = 0. -/
theorem adem_binomial (n a b : ℕ) (hab : a < 2 * b) :
    (n.choose b : F) * ((n + b).choose a : F) =
      ∑ q ∈ Finset.range (a / 2 + 1),
        ((b - q - 1).choose (a - 2 * q) : F) * (n.choose q : F) *
          ((n + q).choose (a + b - q) : F) := by
  let t : Polynomial F := X
  -- Both pairs (A,B) have the same A+B and A²B.
  have symm :
      (1 + X * C (t * (1 + t)) + X * C (1 : Polynomial F) +
        X ^ 3 * C ((t * (1 + t)) ^ 2 * 1)) ^ n =
      (1 + X * C (1 + t) + X * C (t ^ 2) + X ^ 3 * C ((1 + t) ^ 2 * t ^ 2)) ^ n := by
    simp only [map_one, map_mul, map_add, map_pow]
    ring
  have h := congrArg (fun P : Polynomial (Polynomial F) => P.coeff (a + b)) symm
  rw [square_expansion, square_expansion] at h
  have hw := congrArg (fun P : Polynomial F =>
    (P * (1 + X) ^ (2 ^ (a + 1) - a - 1)).coeff a) h
  simp only [t, Finset.sum_mul, finsetSum_coeff, smul_mul_assoc] at hw
  simp only [Polynomial.smul_eq_C_mul, coeff_C_mul, right_weight a b _ hab] at hw
  rw [← Finset.sum_subset (Finset.range_mono (show a / 2 + 1 ≤ a + b + 1 by omega))
    (f := fun q => (n.choose q : F) * ((n + q).choose (a + b - q) : F) *
      (if 2 * q ≤ a then ((b - q - 1).choose (a - 2 * q) : F) else 0))] at hw
  · rw [Finset.sum_eq_single b] at hw
    · rw [left_weight a b b (by omega), ite_eq_left rfl, mul_one, Nat.add_sub_cancel] at hw
      refine hw.trans (Finset.sum_congr rfl fun q hq => ?_)
      have := Finset.mem_range.mp hq
      rw [ite_eq_left (by omega)]
      ring
    · intro q hq hne
      rw [left_weight a b q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)),
        ite_eq_right hne, mul_zero]
    · simp
  · intro q _ hq
    simp only [Finset.mem_range] at hq
    rw [ite_eq_right (by omega), mul_zero]

-- Changing the output degree along an equality preserves the monomial coefficient.
private lemma polynomial_composite (a b n d : ℕ) (e : n + b + a = d) (y : F) :
    (polynomial.composite a b n d e y : F) =
      (n.choose b : F) * ((n + b).choose a : F) * y := by
  subst d
  change ((n + b).choose a : F) * ((n.choose b : F) * y) = _
  ring

/-- The binomial action on the polynomial summand satisfies all Adem relations. -/
theorem polynomial_adem : polynomial.Adem := by
  intro a b hab n y
  change F at y
  change (polynomial.composite a b n (n + b + a) rfl y : F) =
    ∑ j : Fin (a / 2 + 1), ((b - j.val - 1).choose (a - 2 * j.val) : F) •
      (polynomial.composite (a + b - j.val) j.val n (n + b + a) (by omega) y : F)
  rw [polynomial_composite, adem_binomial n a b hab, Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polynomial_composite]
  simp only [mul_assoc]
  rfl

/-- The target of the rank-one extension problem as an unstable module. -/
def polynomialModule : UnstableModule := ⟨polynomial, polynomial_adem⟩

end HigherToposTheory.WielandUnstableSquares
