module

public import HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Non-vanishing of `K̃₀(ℤ[C₂₃])` via an explicit `2 × 2` idempotent matrix

This module constructs an explicit finitely generated projective module over the integral
group ring `ℤ[C₂₃]` (cut out by a `2 × 2` idempotent matrix built from the quadratic Gauss
sum modulo `23`) and proves that its class in `ReducedK0 (MonoidAlgebra ℤ (Multiplicative (ZMod 23)))`
is nonzero. This supplies the algebraic Wall finiteness obstruction used to construct a compact
object of the ∞-category of spaces that is not weakly homotopy equivalent to any finite simplicial
set ([HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017,
printed pp. 422–423).

* `isPrincipal_of_free_equiv_ideal_prod`: elementary determinant lemma showing that if an ideal
  `I` of a commutative ring `S` satisfies `S^(a+1) ≃ₗ[S] I × S^a`, then `I` is principal.
* `C23Ring`: the integral group ring `ℤ[C₂₃]`.
* `c23Idempotent` and `c23Idempotent_sq`: explicit `2 × 2` idempotent matrix over `ℤ[C₂₃]`.
* `c23ProjectiveModule`: the rank-1 finitely generated projective `ℤ[C₂₃]`-module `im(c23Idempotent)`.
* `reducedK0_c23_ne_zero` and `nontrivial_reducedK0_c23`: `[c23ProjectiveModule] ≠ 0` in
  `K̃₀(ℤ[C₂₃])`.
-/

public section

open Polynomial

namespace HigherToposTheory

/-! ### Part 1: Determinant lemma for stably free ideals -/

/-- Elementary determinant lemma: if an ideal `I` of a commutative ring `S` satisfies
`(Fin (a + 1) → S) ≃ₗ[S] I × (Fin a → S)`, then `I` is principal. -/
theorem isPrincipal_of_free_equiv_ideal_prod {S : Type*} [CommRing S] (I : Ideal S) (a : ℕ)
    (e : (Fin (a + 1) → S) ≃ₗ[S] (I × (Fin a → S))) :
    ∃ d : S, I = Ideal.span {d} := by
  let ι : (I × (Fin a → S)) →ₗ[S] (Fin (a + 1) → S) :=
    { toFun := fun p ↦ Fin.cases p.1.1 p.2
      map_add' := fun p q ↦ by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun r p ↦ by
        ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i }
  let M : Matrix (Fin (a + 1)) (Fin (a + 1)) S :=
    fun i j ↦ ι (e (Pi.single j 1)) i
  have hM_mulVec : ∀ v : Fin (a + 1) → S, M.mulVec v = ι (e v) := by
    intro v
    have hv : v = ∑ j : Fin (a + 1), v j • Pi.single j (1 : S) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    ext i
    conv_rhs => rw [hv]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, M]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨M.det, ?_⟩
  apply le_antisymm
  · intro x hx
    let N : Matrix (Fin (a + 1)) (Fin (a + 1)) S :=
      fun i k ↦ Fin.cases (e.symm (⟨x, hx⟩, 0) i) (fun j ↦ e.symm (0, Pi.single j 1) i) k
    have hMN : M * N = Matrix.diagonal (Fin.cases x (fun _ : Fin a ↦ (1 : S))) := by
      ext i k
      have hcol : (M * N) i k = M.mulVec (fun r ↦ N r k) i := rfl
      rw [hcol, hM_mulVec]
      refine Fin.cases ?_ ?_ k
      · have hN0 : (fun r ↦ N r 0) = e.symm (⟨x, hx⟩, 0) := by ext r; rfl
        rw [hN0, LinearEquiv.apply_symm_apply]
        refine Fin.cases ?_ ?_ i
        · simp [ι]
        · intro j; simp [ι]
      · intro j
        have hNj : (fun r ↦ N r j.succ) = e.symm (0, Pi.single j 1) := by ext r; rfl
        rw [hNj, LinearEquiv.apply_symm_apply]
        refine Fin.cases ?_ ?_ i
        · simp [ι, (Fin.succ_ne_zero j).symm]
        · intro l
          simp [ι, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
    have hdet : M.det * N.det = x := by
      rw [← Matrix.det_mul, hMN, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    rw [Ideal.mem_span_singleton]
    exact ⟨N.det, hdet.symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    rw [Matrix.det_succ_row_zero]
    refine Submodule.sum_mem I fun j _ ↦ ?_
    have hM0 : M 0 j ∈ I := (e (Pi.single j 1)).1.2
    have hmul : (-1 : S) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
        ((-1 : S) ^ (j : ℕ) * (M.submatrix Fin.succ j.succAbove).det) * M 0 j := by ring
    rw [hmul]
    exact I.mul_mem_left _ hM0

/-! ### Part 2: The group ring `ℤ[C₂₃]` and its `2 × 2` idempotent matrix -/

/-- The cyclic group `C₂₃` written multiplicatively. -/
abbrev C23 : Type := Multiplicative (ZMod 23)

/-- The integral group ring `ℤ[C₂₃]`. -/
abbrev C23Ring : Type := MonoidAlgebra ℤ C23

/-- The 11 quadratic residues modulo `23`. -/
@[expose] def qr23 : Finset (ZMod 23) := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- The 11 quadratic non-residues modulo `23`. -/
@[expose] def nqr23 : Finset (ZMod 23) := {5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22}

/-- The quadratic Gauss sum element `α = ∑_{r ∈ QR₂₃} t^r` in `ℤ[C₂₃]`. -/
@[expose] noncomputable def c23Alpha : C23Ring :=
  ∑ r ∈ qr23, MonoidAlgebra.single (Multiplicative.ofAdd r) 1

/-- The conjugate Gauss sum element `ᾱ = ∑_{r ∈ NQR₂₃} t^r` in `ℤ[C₂₃]`. -/
@[expose] noncomputable def c23AlphaBar : C23Ring :=
  ∑ r ∈ nqr23, MonoidAlgebra.single (Multiplicative.ofAdd r) 1

/-- The norm element `N = ∑_{k ∈ ZMod 23} t^k` in `ℤ[C₂₃]`. -/
@[expose] noncomputable def c23Norm : C23Ring :=
  ∑ r : ZMod 23, MonoidAlgebra.single (Multiplicative.ofAdd r) 1

private theorem c23_coeff_single (a b : ZMod 23) (c : ℤ) :
    (MonoidAlgebra.single (Multiplicative.ofAdd a) c : C23Ring).coeff (Multiplicative.ofAdd b) =
      if a = b then c else 0 := by
  change (Finsupp.single (Multiplicative.ofAdd a) c) (Multiplicative.ofAdd b) = _
  rw [Finsupp.single_apply]
  simp

private theorem c23_coeff_add (x y : C23Ring) (g : C23) :
    (x + y).coeff g = x.coeff g + y.coeff g := by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem c23_coeff_smul (c : ℤ) (x : C23Ring) (g : C23) :
    (c • x).coeff g = c * x.coeff g := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem c23_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → C23Ring) (g : C23) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, c23_coeff_add, ih]

private theorem c23_coeff_sum_single (s : Finset (ZMod 23)) (k : ZMod 23) :
    (∑ r ∈ s, (MonoidAlgebra.single (Multiplicative.ofAdd r) (1 : ℤ) : C23Ring)).coeff
        (Multiplicative.ofAdd k) =
      if k ∈ s then 1 else 0 := by
  rw [c23_coeff_sum]
  simp only [c23_coeff_single]
  simp [Finset.sum_ite_eq']

private theorem c23_coeff_sum_mul (s t : Finset (ZMod 23)) (k : ZMod 23) :
    ((∑ a ∈ s, (MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℤ) : C23Ring)) *
        (∑ b ∈ t, (MonoidAlgebra.single (Multiplicative.ofAdd b) (1 : ℤ) : C23Ring))).coeff
      (Multiplicative.ofAdd k) =
      ((s ×ˢ t).filter (fun ab ↦ ab.1 + ab.2 = k)).card := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
  rw [c23_coeff_sum]
  simp only [c23_coeff_sum, c23_coeff_single]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem c23Alpha_add_c23AlphaBar : c23Alpha + c23AlphaBar + 1 = c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h1 : (1 : C23Ring) = MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 23)) 1 := rfl
  rw [c23_coeff_add, c23_coeff_add, h1]
  simp only [c23Alpha, c23AlphaBar, c23Norm, c23_coeff_sum_single, c23_coeff_single]
  revert k
  decide

private theorem c23Alpha_sq : c23Alpha * c23Alpha + c23Alpha + 6 = 6 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h6 : (6 : C23Ring) = MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 23)) 6 := by
    rw [show (6 : C23Ring) = (6 : ℤ) • (1 : C23Ring) by simp]
    simp [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
  have h6N : (6 : C23Ring) * c23Norm = (6 : ℤ) • c23Norm := by
    rw [show (6 : C23Ring) = (6 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [c23_coeff_add, c23_coeff_add, h6N, h6, c23_coeff_smul]
  simp only [c23Alpha, c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single, c23_coeff_sum_single, c23_coeff_single]
  revert k
  decide

private theorem c23Alpha_mul_c23AlphaBar : c23Alpha * c23AlphaBar = 6 + 5 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h6 : (6 : C23Ring) = MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 23)) 6 := by
    rw [show (6 : C23Ring) = (6 : ℤ) • (1 : C23Ring) by simp]
    simp [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
  have h5N : (5 : C23Ring) * c23Norm = (5 : ℤ) • c23Norm := by
    rw [show (5 : C23Ring) = (5 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [c23_coeff_add, h5N, h6, c23_coeff_smul]
  simp only [c23Alpha, c23AlphaBar, c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single, c23_coeff_single]
  revert k
  decide

private theorem c23AlphaBar_sq : c23AlphaBar * c23AlphaBar + c23AlphaBar + 6 = 6 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h6 : (6 : C23Ring) = MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 23)) 6 := by
    rw [show (6 : C23Ring) = (6 : ℤ) • (1 : C23Ring) by simp]
    simp [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]
  have h6N : (6 : C23Ring) * c23Norm = (6 : ℤ) • c23Norm := by
    rw [show (6 : C23Ring) = (6 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [c23_coeff_add, c23_coeff_add, h6N, h6, c23_coeff_smul]
  simp only [c23AlphaBar, c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single, c23_coeff_sum_single, c23_coeff_single]
  revert k
  decide

private theorem c23Norm_sq : c23Norm * c23Norm = 23 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h23N : (23 : C23Ring) * c23Norm = (23 : ℤ) • c23Norm := by
    rw [show (23 : C23Ring) = (23 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [h23N, c23_coeff_smul]
  simp only [c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single]
  revert k
  decide

private theorem c23Alpha_mul_c23Norm : c23Alpha * c23Norm = 11 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h11N : (11 : C23Ring) * c23Norm = (11 : ℤ) • c23Norm := by
    rw [show (11 : C23Ring) = (11 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [h11N, c23_coeff_smul]
  simp only [c23Alpha, c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single]
  revert k
  decide

private theorem c23AlphaBar_mul_c23Norm : c23AlphaBar * c23Norm = 11 * c23Norm := by
  ext g
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h11N : (11 : C23Ring) * c23Norm = (11 : ℤ) • c23Norm := by
    rw [show (11 : C23Ring) = (11 : ℤ) • (1 : C23Ring) by simp, smul_mul_assoc, one_mul]
  rw [h11N, c23_coeff_smul]
  simp only [c23AlphaBar, c23Norm]
  rw [c23_coeff_sum_mul, c23_coeff_sum_single]
  revert k
  decide

/-- Explicit `2 × 2` idempotent matrix over `ℤ[C₂₃]` whose image is a rank-1 non-stably-free
projective `ℤ[C₂₃]`-module. -/
@[expose] noncomputable def c23Idempotent : Matrix (Fin 2) (Fin 2) C23Ring :=
  ![![-2 - 8 * c23Norm, -c23Alpha - 44 * c23Norm],
    ![c23AlphaBar + c23Norm, 3 + 8 * c23Norm]]

theorem c23Idempotent_sq : c23Idempotent * c23Idempotent = c23Idempotent := by
  have h2 := c23Alpha_mul_c23AlphaBar
  have h4 := c23Norm_sq
  have h5 := c23Alpha_mul_c23Norm
  have h6 := c23AlphaBar_mul_c23Norm
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [c23Idempotent, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination -h2 - h5 - 44 * h6 + 20 * h4
  · ring
  · ring
  · linear_combination -h2 - h5 - 44 * h6 + 20 * h4

/-- The rank-1 finitely generated projective `ℤ[C₂₃]`-module cut out by `c23Idempotent`. -/
@[expose] noncomputable def c23ProjectiveModule : FgProjMod C23Ring :=
  FgProjMod.ofIdempotent c23Idempotent c23Idempotent_sq

/-! ### Part 3: The cyclotomic ring `ℤ[ζ₂₃]` and non-principality of `(2, ᾱ)` -/

/-- The 23rd cyclotomic polynomial `Φ₂₃(X) = ∑_{i < 23} X^i` over `ℤ`. -/
private noncomputable def phi23 : ℤ[X] :=
  ∑ i ∈ Finset.range 23, Polynomial.X ^ i

private theorem phi23_natDegree : phi23.natDegree = 22 := by
  have hsplit : phi23 = (∑ i ∈ Finset.range 22, Polynomial.X ^ i) + Polynomial.X ^ 22 := by
    unfold phi23
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hlt : (∑ i ∈ Finset.range 22, (Polynomial.X : ℤ[X]) ^ i).natDegree <
      ((Polynomial.X : ℤ[X]) ^ 22).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by norm_num, fun i hi ↦ ?_⟩
    change ((Polynomial.X : ℤ[X]) ^ i).natDegree < 22
    rw [Polynomial.natDegree_X_pow]
    exact Finset.mem_range.1 hi
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem phi23_monic : phi23.Monic := by
  have hsplit : phi23 = (∑ i ∈ Finset.range 22, Polynomial.X ^ i) + Polynomial.X ^ 22 := by
    unfold phi23
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hlt : (∑ i ∈ Finset.range 22, (Polynomial.X : ℤ[X]) ^ i).degree <
      ((Polynomial.X : ℤ[X]) ^ 22).degree := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by rw [Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe 22)]
    intro i hi
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact_mod_cast Finset.mem_range.1 hi
  exact (Polynomial.monic_X_pow 22).add_of_right hlt

/-- The ring `ℤ[ζ₂₃] = ℤ[X] / (Φ₂₃(X))`. -/
private abbrev Zeta23 : Type := AdjoinRoot phi23

private noncomputable def zeta23 : Zeta23 := AdjoinRoot.root phi23

private theorem eval₂_phi23 (r : Zeta23) :
    phi23.eval₂ (AdjoinRoot.of phi23) r = ∑ i ∈ Finset.range 23, r ^ i := by
  change (Polynomial.eval₂RingHom (AdjoinRoot.of phi23) r) (∑ i ∈ Finset.range 23, Polynomial.X ^ i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem zeta23_sum_eq_zero : ∑ i ∈ Finset.range 23, zeta23 ^ i = 0 := by
  rw [← eval₂_phi23]
  exact AdjoinRoot.eval₂_root phi23

private theorem zeta23_pow_23 : zeta23 ^ 23 = 1 := by
  have hmul : (zeta23 - 1) * (∑ i ∈ Finset.range 23, zeta23 ^ i) = zeta23 ^ 23 - 1 := by
    have h := mul_geom_sum zeta23 23
    simpa [mul_comm] using h
  rw [zeta23_sum_eq_zero, mul_zero] at hmul
  exact sub_eq_zero.1 hmul.symm

private theorem zeta23_pow_zmod_add (a b : ZMod 23) :
    zeta23 ^ (a + b).val = zeta23 ^ a.val * zeta23 ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 23, pow_add, pow_mul, zeta23_pow_23, one_pow,
    one_mul]

/-- The canonical ring homomorphism `ℤ[C₂₃] →+* ℤ[ζ₂₃]` sending `t^k ↦ ζ₂₃^k`. -/
private noncomputable def toZeta23 : C23Ring →+* Zeta23 :=
  (MonoidAlgebra.lift ℤ Zeta23 C23
    { toFun := fun g : C23 ↦ zeta23 ^ (Multiplicative.toAdd g).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul]
        exact zeta23_pow_zmod_add _ _ }).toRingHom

private theorem toZeta23_single (r : ZMod 23) (c : ℤ) :
    toZeta23 (MonoidAlgebra.single (Multiplicative.ofAdd r) c) = (c : Zeta23) * zeta23 ^ r.val := by
  change (MonoidAlgebra.lift ℤ Zeta23 C23 _) (MonoidAlgebra.single (Multiplicative.ofAdd r) c) = _
  rw [MonoidAlgebra.lift_single]
  simp [zsmul_eq_mul]

private theorem toZeta23_norm : toZeta23 c23Norm = 0 := by
  unfold c23Norm
  rw [map_sum]
  simp only [toZeta23_single, Int.cast_one, one_mul]
  have hbij : (∑ r : ZMod 23, zeta23 ^ r.val) = ∑ i ∈ Finset.range 23, zeta23 ^ i := by
    refine Finset.sum_nbij' (fun r : ZMod 23 ↦ r.val) (fun i : ℕ ↦ (i : ZMod 23)) ?_ ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.2 r.val_lt
    · intro _ _; exact Finset.mem_univ _
    · intro r _; exact ZMod.natCast_zmod_val r
    · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
    · intro _ _; rfl
  rw [hbij, zeta23_sum_eq_zero]

private noncomputable def alphaZ : Zeta23 := toZeta23 c23Alpha
private noncomputable def alphaBarZ : Zeta23 := toZeta23 c23AlphaBar

private theorem alphaZ_add_alphaBarZ : alphaZ + alphaBarZ = -1 := by
  have h := congrArg toZeta23 c23Alpha_add_c23AlphaBar
  simp only [map_add, map_one, toZeta23_norm] at h
  change alphaZ + alphaBarZ + 1 = 0 at h
  linear_combination h

private theorem alphaZ_mul_alphaBarZ : alphaZ * alphaBarZ = 6 := by
  have h := congrArg toZeta23 c23Alpha_mul_c23AlphaBar
  simp only [map_mul, map_add, map_ofNat, toZeta23_norm, mul_zero, add_zero] at h
  exact h

/-- The `ℤ`-basis `{1, ζ₂₃, ..., ζ₂₃²¹}` of `Zeta23`. -/
private noncomputable def zeta23Basis : Module.Basis (Fin 22) ℤ Zeta23 :=
  (AdjoinRoot.powerBasis' phi23_monic).basis.reindex (finCongr phi23_natDegree)

private theorem zeta23Basis_apply (i : Fin 22) : zeta23Basis i = zeta23 ^ (i : ℕ) := by
  unfold zeta23Basis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private instance : Module.Free ℤ Zeta23 := Module.Free.of_basis zeta23Basis
private instance : Module.Finite ℤ Zeta23 := Module.Finite.of_basis zeta23Basis

private theorem zeta23_finrank : Module.finrank ℤ Zeta23 = 22 := by
  rw [Module.finrank_eq_card_basis zeta23Basis, Fintype.card_fin]

private theorem zeta23_mul_two_injective : Function.Injective (fun x : Zeta23 ↦ (2 : Zeta23) * x) := by
  intro x y hxy
  apply zeta23Basis.repr.injective
  ext i
  have h2 : (2 : ℤ) • x = (2 : ℤ) • y := by simpa [zsmul_eq_mul] using hxy
  have hi := congrArg (fun z ↦ zeta23Basis.repr z i) h2
  simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
  omega

/-- The two conjugate ideals `(2, α)` and `(2, ᾱ)` of `ℤ[ζ₂₃]`. -/
private noncomputable def I23 : Ideal Zeta23 := Ideal.span {2, alphaZ}
private noncomputable def I23Bar : Ideal Zeta23 := Ideal.span {2, alphaBarZ}

/-- The image of `c23Idempotent.map toZeta23` is isomorphic to `I23Bar = (2, ᾱ)` as a
`ℤ[ζ₂₃]`-module. -/
private noncomputable def c23Idempotent_map_equiv_I23Bar :
    (FgProjMod.ofIdempotent (c23Idempotent.map toZeta23) (by
      have h : (c23Idempotent * c23Idempotent).map toZeta23 =
          c23Idempotent.map toZeta23 * c23Idempotent.map toZeta23 := by
        apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_mul]
      rw [← h, c23Idempotent_sq])).carrier ≃ₗ[Zeta23] I23Bar := by
  let EZ : Matrix (Fin 2) (Fin 2) Zeta23 := c23Idempotent.map toZeta23
  have hEZ : EZ = ![![-2, -alphaZ], ![alphaBarZ, 3]] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · change toZeta23 (c23Idempotent 0 0) = -2
      simp [c23Idempotent, toZeta23_norm, map_ofNat]
    · change toZeta23 (c23Idempotent 0 1) = -alphaZ
      simp [c23Idempotent, toZeta23_norm, alphaZ]
    · change toZeta23 (c23Idempotent 1 0) = alphaBarZ
      simp [c23Idempotent, toZeta23_norm, alphaBarZ]
    · change toZeta23 (c23Idempotent 1 1) = 3
      simp [c23Idempotent, toZeta23_norm, map_ofNat]
  have hmul : ∀ u : Fin 2 → Zeta23,
      rightMulLinear EZ u 0 = (-2) * u 0 + alphaBarZ * u 1 ∧
      rightMulLinear EZ u 1 = (-alphaZ) * u 0 + 3 * u 1 := by
    intro u
    constructor <;>
      (rw [rightMulLinear_apply, Fin.sum_univ_two, hEZ];
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  have hrel : ∀ x : (rightMulLinear EZ).range, 2 * x.1 1 = alphaZ * x.1 0 := by
    intro x
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨h0, h1⟩ := hmul u
    rw [← hu, h0, h1]
    linear_combination -u 1 * alphaZ_mul_alphaBarZ
  have hmem : ∀ x : (rightMulLinear EZ).range, x.1 0 ∈ I23Bar := by
    intro x
    obtain ⟨u, hu⟩ := x.2
    rw [← hu, (hmul u).1]
    refine I23Bar.add_mem ?_ ?_
    · rw [show (-2 : Zeta23) * u 0 = (-u 0) * 2 by ring]
      exact I23Bar.mul_mem_left _ (Ideal.subset_span (by simp))
    · rw [mul_comm]
      exact I23Bar.mul_mem_left _ (Ideal.subset_span (by simp))
  let φ : (rightMulLinear EZ).range →ₗ[Zeta23] I23Bar :=
    { toFun := fun x ↦ ⟨x.1 0, hmem x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x y hxy
    have h0 : x.1 0 = y.1 0 := congrArg Subtype.val hxy
    have h1 : x.1 1 = y.1 1 := zeta23_mul_two_injective (by
      change 2 * x.1 1 = 2 * y.1 1
      rw [hrel x, hrel y, h0])
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨z, hz⟩
    rw [I23Bar, Ideal.mem_span_pair] at hz
    obtain ⟨r, s, rfl⟩ := hz
    let u : Fin 2 → Zeta23 := ![-r, s]
    refine ⟨⟨rightMulLinear EZ u, u, rfl⟩, Subtype.ext ?_⟩
    change rightMulLinear EZ u 0 = r * 2 + s * alphaBarZ
    rw [(hmul u).1]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Left multiplication by a unit `k ∈ (ZMod 23)ˣ` as an equivalence `ZMod 23 ≃ ZMod 23`. -/
private def zmodMulLeft (k : (ZMod 23)ˣ) : ZMod 23 ≃ ZMod 23 where
  toFun r := (k : ZMod 23) * r
  invFun r := ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * r
  left_inv r := by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv r := by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The Galois automorphisms `σ_k : ζ₂₃ ↦ ζ₂₃^k` of `Zeta23` for `k ∈ (ZMod 23)ˣ`. -/
private noncomputable def sigmaHom (k : (ZMod 23)ˣ) : Zeta23 →+* Zeta23 :=
  AdjoinRoot.lift (AdjoinRoot.of phi23) (zeta23 ^ (k : ZMod 23).val) (by
    rw [eval₂_phi23]
    have hbij : (∑ i ∈ Finset.range 23, (zeta23 ^ (k : ZMod 23).val) ^ i) =
        ∑ r : ZMod 23, zeta23 ^ r.val := by
      have h1 : (∑ i ∈ Finset.range 23, (zeta23 ^ (k : ZMod 23).val) ^ i) =
          ∑ r : ZMod 23, zeta23 ^ ((k : ZMod 23) * r).val := by
        refine Finset.sum_nbij' (fun i : ℕ ↦ (i : ZMod 23)) (fun r : ZMod 23 ↦ r.val) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r _; exact Finset.mem_range.2 r.val_lt
        · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
        · intro r _; exact ZMod.natCast_zmod_val r
        · intro i hi
          rw [← pow_mul, ZMod.val_mul, ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)]
          conv_lhs => rw [← Nat.div_add_mod ((k : ZMod 23).val * i) 23, pow_add, pow_mul,
            zeta23_pow_23, one_pow, one_mul]
      rw [h1]
      exact Fintype.sum_equiv (zmodMulLeft k) _ _ (fun _ ↦ rfl)
    rw [hbij]
    have h2 : (∑ r : ZMod 23, zeta23 ^ r.val) = ∑ i ∈ Finset.range 23, zeta23 ^ i := by
      refine Finset.sum_nbij' (fun r : ZMod 23 ↦ r.val) (fun i : ℕ ↦ (i : ZMod 23)) ?_ ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.2 r.val_lt
      · intro _ _; exact Finset.mem_univ _
      · intro r _; exact ZMod.natCast_zmod_val r
      · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
      · intro _ _; rfl
    rw [h2, zeta23_sum_eq_zero])

private theorem sigmaHom_zeta23 (k : (ZMod 23)ˣ) :
    sigmaHom k zeta23 = zeta23 ^ (k : ZMod 23).val :=
  AdjoinRoot.lift_root _

private theorem sigmaHom_zeta23_pow (k : (ZMod 23)ˣ) (r : ZMod 23) :
    sigmaHom k (zeta23 ^ r.val) = zeta23 ^ ((k : ZMod 23) * r).val := by
  rw [map_pow, sigmaHom_zeta23, ← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← Nat.div_add_mod ((k : ZMod 23).val * r.val) 23, pow_add, pow_mul,
    zeta23_pow_23, one_pow, one_mul]

private theorem sigmaHom_comp (k l : (ZMod 23)ˣ) :
    (sigmaHom k).comp (sigmaHom l) = sigmaHom (k * l) := by
  apply AdjoinRoot.ringHom_ext
  · ext z; simp [sigmaHom]
  · simp only [RingHom.comp_apply]
    change sigmaHom k (sigmaHom l zeta23) = sigmaHom (k * l) zeta23
    rw [sigmaHom_zeta23, sigmaHom_zeta23_pow, sigmaHom_zeta23, Units.val_mul]

private theorem sigmaHom_one : sigmaHom 1 = RingHom.id Zeta23 := by
  apply AdjoinRoot.ringHom_ext
  · ext z; simp [sigmaHom]
  · change sigmaHom 1 zeta23 = zeta23
    rw [sigmaHom_zeta23]
    have h1 : ((1 : (ZMod 23)ˣ) : ZMod 23).val = 1 := by decide
    rw [h1, pow_one]

private noncomputable def sigmaEquiv (k : (ZMod 23)ˣ) : Zeta23 ≃+* Zeta23 :=
  RingEquiv.ofRingHom (sigmaHom k) (sigmaHom k⁻¹)
    (by rw [sigmaHom_comp, mul_inv_cancel, sigmaHom_one])
    (by rw [sigmaHom_comp, inv_mul_cancel, sigmaHom_one])

private theorem alphaZ_eq_sum : alphaZ = ∑ r ∈ qr23, zeta23 ^ r.val := by
  simp [alphaZ, c23Alpha, map_sum, toZeta23_single]

private theorem alphaBarZ_eq_sum : alphaBarZ = ∑ r ∈ nqr23, zeta23 ^ r.val := by
  simp [alphaBarZ, c23AlphaBar, map_sum, toZeta23_single]

private theorem sigmaHom_neg_one_alphaZ : sigmaHom (-1) alphaZ = alphaBarZ := by
  rw [alphaZ_eq_sum, alphaBarZ_eq_sum, map_sum]
  simp only [sigmaHom_zeta23_pow]
  refine Finset.sum_nbij (fun r ↦ (-1 : ZMod 23) * r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr; revert r hr; decide
  · intro a _ b _ h; simpa using h
  · intro b hb
    refine ⟨-b, ?_, by ring⟩
    revert b hb; decide

/-- Every unit `k ∈ qr23` fixes `alphaZ` and `alphaBarZ`. -/
private theorem sigmaHom_qr_alphaZ (k : (ZMod 23)ˣ) (hk : (k : ZMod 23) ∈ qr23) :
    sigmaHom k alphaZ = alphaZ := by
  rw [alphaZ_eq_sum, map_sum]
  simp only [sigmaHom_zeta23_pow]
  have hmem : ∀ r ∈ qr23, (k : ZMod 23) * r ∈ qr23 := by
    have hk' : (k : ZMod 23) ∈ qr23 := hk
    generalize (k : ZMod 23) = a at hk' ⊢
    intro r hr; revert a hk' r hr; decide
  refine Finset.sum_nbij (fun r ↦ (k : ZMod 23) * r) hmem ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b _ h; exact k.isUnit.mul_left_cancel h
  · intro b hb
    refine ⟨(k⁻¹ : (ZMod 23)ˣ) * b, ?_, by simp [← mul_assoc]⟩
    have hinv : ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) ∈ qr23 := by
      have h1 : (k : ZMod 23) * ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      generalize (k : ZMod 23) = a at hk h1
      generalize ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) = c at h1 ⊢
      revert a c hk h1; decide
    have hmul : ∀ a ∈ qr23, ∀ r ∈ qr23, a * r ∈ qr23 := by decide
    exact hmul _ hinv b hb

private theorem sigmaHom_qr_alphaBarZ (k : (ZMod 23)ˣ) (hk : (k : ZMod 23) ∈ qr23) :
    sigmaHom k alphaBarZ = alphaBarZ := by
  have h : alphaBarZ = -1 - alphaZ := by linear_combination alphaZ_add_alphaBarZ
  rw [h, map_sub, map_neg, map_one, sigmaHom_qr_alphaZ k hk]

private theorem finsupp_sum_apply_fin22 (s : Finset (Fin 22)) (h : Fin 22 → (Fin 22 →₀ ℤ))
    (i : Fin 22) : (∑ x ∈ s, h x) i = ∑ x ∈ s, h x i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

/-- Cardinality of `Zeta23 ⧸ (2)` is `2^22`. -/
private theorem natCard_quotient_two : Nat.card (Zeta23 ⧸ Ideal.span {(2 : Zeta23)}) = 2 ^ 22 := by
  let f : Zeta23 →ₗ[ℤ] (Fin 22 → ZMod 2) :=
    { toFun := fun x i ↦ (zeta23Basis.repr x i : ZMod 2)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by
        ext i
        change ((zeta23Basis.repr (r • x) i : ℤ) : ZMod 2) = r • ((zeta23Basis.repr x i : ℤ) : ZMod 2)
        rw [map_zsmul]
        simp }
  have hsurj : Function.Surjective f := by
    intro g
    refine ⟨∑ i : Fin 22, ((g i).val : ℤ) • zeta23Basis i, ?_⟩
    ext i
    change ((zeta23Basis.repr (∑ j : Fin 22, ((g j).val : ℤ) • zeta23Basis j) i : ℤ) : ZMod 2) = g i
    rw [map_sum, finsupp_sum_apply_fin22]
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : LinearMap.ker f = (Ideal.span {(2 : Zeta23)}).restrictScalars ℤ := by
    ext x
    rw [LinearMap.mem_ker]
    change f x = 0 ↔ x ∈ Ideal.span {(2 : Zeta23)}
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hx
      have hdiv : ∀ i : Fin 22, (2 : ℤ) ∣ zeta23Basis.repr x i := fun i ↦ by
        have hi : ((zeta23Basis.repr x i : ℤ) : ZMod 2) = 0 := congrFun hx i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hi
      choose c hc using hdiv
      refine ⟨∑ i : Fin 22, c i • zeta23Basis i, ?_⟩
      rw [← zeta23Basis.sum_repr x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hc i, mul_smul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    · rintro ⟨y, rfl⟩
      ext i
      change ((zeta23Basis.repr (2 * y) i : ℤ) : ZMod 2) = 0
      rw [show (2 : Zeta23) * y = (2 : ℤ) • y by simp [zsmul_eq_mul], map_zsmul]
      have h20 : (2 : ZMod 2) = 0 := rfl
      simp [h20]
  let e : (Zeta23 ⧸ Ideal.span {(2 : Zeta23)}) ≃ (Fin 22 → ZMod 2) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).toEquiv.trans
      (LinearMap.quotKerEquivOfSurjective f hsurj).toEquiv
  rw [Nat.card_congr e, Nat.card_pi]
  simp

private theorem I23_sup_I23Bar : I23 ⊔ I23Bar = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Zeta23) = (-alphaZ) + (-alphaBarZ) := by linear_combination alphaZ_add_alphaBarZ
  rw [h1]
  exact Submodule.add_mem_sup
    (I23.neg_mem (Ideal.subset_span (by simp)))
    (I23Bar.neg_mem (Ideal.subset_span (by simp)))

private theorem I23_inf_I23Bar : I23 ⊓ I23Bar = Ideal.span {(2 : Zeta23)} := by
  apply le_antisymm
  · intro z ⟨hz1, hz2⟩
    have h1 : z = (-z) * alphaZ + (-z) * alphaBarZ := by
      linear_combination z * alphaZ_add_alphaBarZ
    rw [h1]
    have ha : (-z) * alphaZ ∈ Ideal.span {(2 : Zeta23)} := by
      have hz2' : z ∈ Ideal.span ({2, alphaBarZ} : Set Zeta23) := hz2
      rw [Ideal.mem_span_pair] at hz2'
      obtain ⟨r, s, rfl⟩ := hz2'
      rw [Ideal.mem_span_singleton]
      refine ⟨-(r * alphaZ + 3 * s), ?_⟩
      linear_combination -s * alphaZ_mul_alphaBarZ
    have hb : (-z) * alphaBarZ ∈ Ideal.span {(2 : Zeta23)} := by
      have hz1' : z ∈ Ideal.span ({2, alphaZ} : Set Zeta23) := hz1
      rw [Ideal.mem_span_pair] at hz1'
      obtain ⟨r, s, rfl⟩ := hz1'
      rw [Ideal.mem_span_singleton]
      refine ⟨-(r * alphaBarZ + 3 * s), ?_⟩
      linear_combination -s * alphaZ_mul_alphaBarZ
    exact (Ideal.span {(2 : Zeta23)}).add_mem ha hb
  · rw [le_inf_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

/-- Cardinality of `Zeta23 ⧸ I23` and `Zeta23 ⧸ I23Bar` is `2^11`. -/
private theorem natCard_quotient_I23_and_I23Bar :
    Nat.card (Zeta23 ⧸ I23) = 2 ^ 11 ∧ Nat.card (Zeta23 ⧸ I23Bar) = 2 ^ 11 := by
  have hcop : IsCoprime I23 I23Bar := Ideal.isCoprime_iff_sup_eq.2 I23_sup_I23Bar
  let eCRT : (Zeta23 ⧸ (I23 ⊓ I23Bar)) ≃+* (Zeta23 ⧸ I23) × (Zeta23 ⧸ I23Bar) :=
    Ideal.quotientInfEquivQuotientProd I23 I23Bar hcop
  have hmap : I23.map (sigmaEquiv (-1) : Zeta23 →+* Zeta23) = I23Bar := by
    rw [I23, Ideal.map_span, Set.image_pair]
    change Ideal.span {sigmaHom (-1) 2, sigmaHom (-1) alphaZ} = I23Bar
    rw [map_ofNat, sigmaHom_neg_one_alphaZ]
    rfl
  let eSwap : (Zeta23 ⧸ I23) ≃+* (Zeta23 ⧸ I23Bar) :=
    Ideal.quotientEquiv I23 I23Bar (sigmaEquiv (-1)) hmap.symm
  have hcard_eq : Nat.card (Zeta23 ⧸ I23) = Nat.card (Zeta23 ⧸ I23Bar) :=
    Nat.card_congr eSwap.toEquiv
  have hprod : Nat.card (Zeta23 ⧸ I23) * Nat.card (Zeta23 ⧸ I23Bar) = 2 ^ 22 := by
    rw [← Nat.card_prod, ← Nat.card_congr eCRT.toEquiv, I23_inf_I23Bar, natCard_quotient_two]
  rw [← hcard_eq] at hprod
  have hval : Nat.card (Zeta23 ⧸ I23) = 2 ^ 11 := by
    nlinarith [Nat.zero_le (Nat.card (Zeta23 ⧸ I23))]
  exact ⟨hval, hcard_eq.symm.trans hval⟩

private theorem zmod23_isUnit_of_ne_zero (r : ZMod 23) (hr : r ≠ 0) : IsUnit r := by
  revert r hr; decide

/-- An element of `Zeta23` fixed by every `σ_k` (`k ∈ qr23`) lies in `ℤ + ℤ·α`. -/
private theorem mem_Z_add_Z_alpha_of_fixed (y : Zeta23)
    (hfix : ∀ k : (ZMod 23)ˣ, (k : ZMod 23) ∈ qr23 → sigmaHom k y = y) :
    ∃ a b : ℤ, y = (a : Zeta23) + (b : Zeta23) * alphaZ := by
  let c : ZMod 23 → ℤ := fun r ↦
    if h : r.val < 22 then zeta23Basis.repr y ⟨r.val, h⟩ else 0
  have h22_val : (22 : ZMod 23).val = 22 := by decide
  have hc22 : c (22 : ZMod 23) = 0 := by simp [c, h22_val]
  have hy : y = ∑ r : ZMod 23, (c r : Zeta23) * zeta23 ^ r.val := by
    conv_lhs => rw [← zeta23Basis.sum_repr y]
    symm
    have hsplit : (∑ r : ZMod 23, (c r : Zeta23) * zeta23 ^ r.val) =
        ∑ i ∈ Finset.range 23, (c (i : ZMod 23) : Zeta23) * zeta23 ^ i := by
      refine Finset.sum_nbij' (fun r : ZMod 23 ↦ r.val) (fun i : ℕ ↦ (i : ZMod 23)) ?_ ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.2 r.val_lt
      · intro _ _; exact Finset.mem_univ _
      · intro r _; exact ZMod.natCast_zmod_val r
      · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
      · intro r _; simp
    rw [hsplit, Finset.sum_range_succ]
    have h22_cast : ((22 : ℕ) : ZMod 23) = (22 : ZMod 23) := rfl
    rw [h22_cast, hc22, Int.cast_zero, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((i : ℕ) : ZMod 23).val = i.val := ZMod.val_natCast_of_lt (by omega)
    have hc_i : c ((i : ℕ) : ZMod 23) = zeta23Basis.repr y i := by
      simp only [c, hi, i.isLt, ↓reduceDIte]
    rw [hc_i, zeta23Basis_apply, zsmul_eq_mul]
  have huniq : ∀ d : ZMod 23 → ℤ,
      (∑ r : ZMod 23, (d r : Zeta23) * zeta23 ^ r.val) = 0 →
      ∀ r : ZMod 23, d r = d (22 : ZMod 23) := by
    intro d hd
    have hsub : (∑ i : Fin 22, (d (i : ZMod 23) - d (22 : ZMod 23)) • zeta23Basis i) = 0 := by
      have hsum0 : (d (22 : ZMod 23) : Zeta23) * (∑ r : ZMod 23, zeta23 ^ r.val) = 0 := by
        have hbij : (∑ r : ZMod 23, zeta23 ^ r.val) = ∑ i ∈ Finset.range 23, zeta23 ^ i := by
          refine Finset.sum_nbij' (fun r : ZMod 23 ↦ r.val) (fun i : ℕ ↦ (i : ZMod 23)) ?_ ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_range.2 r.val_lt
          · intro _ _; exact Finset.mem_univ _
          · intro r _; exact ZMod.natCast_zmod_val r
          · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
          · intro _ _; rfl
        rw [hbij, zeta23_sum_eq_zero, mul_zero]
      have hdiff : (∑ r : ZMod 23, ((d r - d (22 : ZMod 23) : ℤ) : Zeta23) * zeta23 ^ r.val) = 0 := by
        simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hsum0,
          sub_self]
      have hsplit : (∑ r : ZMod 23, ((d r - d (22 : ZMod 23) : ℤ) : Zeta23) * zeta23 ^ r.val) =
          ∑ i ∈ Finset.range 23, ((d (i : ZMod 23) - d (22 : ZMod 23) : ℤ) : Zeta23) * zeta23 ^ i := by
        refine Finset.sum_nbij' (fun r : ZMod 23 ↦ r.val) (fun i : ℕ ↦ (i : ZMod 23)) ?_ ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_range.2 r.val_lt
        · intro _ _; exact Finset.mem_univ _
        · intro r _; exact ZMod.natCast_zmod_val r
        · intro i hi; exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
        · intro r _; simp
      rw [hsplit, Finset.sum_range_succ] at hdiff
      have h22_cast : ((22 : ℕ) : ZMod 23) = (22 : ZMod 23) := rfl
      rw [h22_cast, sub_self, Int.cast_zero, zero_mul, add_zero] at hdiff
      rw [← Fin.sum_univ_eq_sum_range] at hdiff
      convert hdiff using 2 with i
      rw [zeta23Basis_apply, zsmul_eq_mul]
    intro r
    by_cases hr : r.val < 22
    · have hi := congrArg (fun z ↦ zeta23Basis.repr z ⟨r.val, hr⟩) hsub
      rw [map_sum, map_zero, finsupp_sum_apply_fin22] at hi
      simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hi
      have hr' : ((r.val : ℕ) : ZMod 23) = r := ZMod.natCast_zmod_val r
      rw [hr'] at hi
      omega
    · have hr22 : r.val = 22 := by have := r.val_lt; omega
      have hreq : r = (22 : ZMod 23) := by
        rw [← ZMod.natCast_zmod_val r, hr22]
        rfl
      rw [hreq]
  have hconst : ∀ k : (ZMod 23)ˣ, (k : ZMod 23) ∈ qr23 → ∀ r : ZMod 23,
      c (((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * r) = c r := by
    intro k hk
    have hsig : sigmaHom k y =
        ∑ r : ZMod 23, (c (((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * r) : Zeta23) * zeta23 ^ r.val := by
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_mul, map_intCast, sigmaHom_zeta23_pow]
      refine Fintype.sum_equiv (zmodMulLeft k) _ _ fun r ↦ ?_
      change (c r : Zeta23) * zeta23 ^ ((k : ZMod 23) * r).val =
        (c (((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * ((k : ZMod 23) * r)) : Zeta23) *
          zeta23 ^ ((k : ZMod 23) * r).val
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hzero : (∑ r : ZMod 23,
        ((c (((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * r) - c r : ℤ) : Zeta23) * zeta23 ^ r.val) = 0 := by
      simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← hsig, ← hy, hfix k hk, sub_self]
    have hall := huniq (fun r ↦ c (((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) * r) - c r) hzero
    have h0 := hall 0
    simp only [mul_zero, sub_self] at h0
    intro r
    have hr := hall r
    omega
  have hqr : ∀ r ∈ qr23, c r = c 1 := by
    intro r hr
    have hne : r ≠ 0 := by revert r hr; decide
    obtain ⟨u, rfl⟩ := zmod23_isUnit_of_ne_zero r hne
    have hinv : ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) ∈ qr23 := by
      have h1 : (u : ZMod 23) * ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      generalize (u : ZMod 23) = a at hr h1
      generalize ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) = b at h1 ⊢
      revert a b hr h1; decide
    have h := hconst u⁻¹ hinv 1
    simpa using h
  have hnqr : ∀ r ∈ nqr23, c r = 0 := by
    intro r hr
    have hne : -r ≠ 0 := by revert r hr; decide
    have hneg_qr : -r ∈ qr23 := by revert r hr; decide
    obtain ⟨u, hu⟩ := zmod23_isUnit_of_ne_zero (-r) hne
    have hu_qr : (u : ZMod 23) ∈ qr23 := hu.symm ▸ hneg_qr
    have hinv : ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) ∈ qr23 := by
      have h1 : (u : ZMod 23) * ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      generalize (u : ZMod 23) = a at hu_qr h1
      generalize ((u⁻¹ : (ZMod 23)ˣ) : ZMod 23) = b at h1 ⊢
      revert a b hu_qr h1; decide
    have h := hconst u⁻¹ hinv (22 : ZMod 23)
    have h22_neg1 : (22 : ZMod 23) = -1 := by decide
    have hmul : (u : ZMod 23) * (22 : ZMod 23) = r := by
      rw [hu, h22_neg1]; ring
    simp only [inv_inv, hmul] at h
    rw [h, hc22]
  refine ⟨c 0, c 1, ?_⟩
  rw [hy, alphaZ_eq_sum, Finset.mul_sum]
  have huniv : (Finset.univ : Finset (ZMod 23)) = insert 0 (qr23 ∪ nqr23) := by decide
  have h0not : (0 : ZMod 23) ∉ qr23 ∪ nqr23 := by decide
  have hdisj : Disjoint qr23 nqr23 := by decide
  rw [huniv, Finset.sum_insert h0not, Finset.sum_union hdisj]
  have hsum_nqr : (∑ r ∈ nqr23, (c r : Zeta23) * zeta23 ^ r.val) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by rw [hnqr r hr, Int.cast_zero, zero_mul]
  have hsum_qr : (∑ r ∈ qr23, (c r : Zeta23) * zeta23 ^ r.val) =
      ∑ r ∈ qr23, (c 1 : Zeta23) * zeta23 ^ r.val :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hqr r hr]
  rw [hsum_nqr, add_zero, hsum_qr]
  simp

/-- Elementary arithmetic fact: every integer solution to `a² - ab + 6b² = 2048` has both
`a` and `b` even. -/
private theorem even_of_norm_eq_2048 (a b : ℤ) (h : a ^ 2 - a * b + 6 * b ^ 2 = 2048) :
    2 ∣ a ∧ 2 ∣ b := by
  have h23 : (2 * a - b) ^ 2 + 23 * b ^ 2 = 8192 := by linarith
  have hb_even : 2 ∣ b := by
    by_contra hodd
    have hb_le : b ^ 2 ≤ 356 := by nlinarith [sq_nonneg (2 * a - b)]
    have hbl : -18 ≤ b := by nlinarith
    have hbu : b ≤ 18 := by nlinarith
    have hsq : ∃ t : ℤ, t ^ 2 + 23 * b ^ 2 = 8192 := ⟨2 * a - b, h23⟩
    interval_cases b
    all_goals first
      | exact absurd (by decide : (2 : ℤ) ∣ _) hodd
      | (rcases hsq with ⟨t, ht⟩
         have htl : -91 ≤ t := by nlinarith
         have htu : t ≤ 91 := by nlinarith
         interval_cases t <;> omega)
  obtain ⟨k, rfl⟩ := hb_even
  have ha_even : 2 ∣ a := by
    by_contra hodd
    have : a = 2 * (a / 2) + 1 := by omega
    rw [this] at h
    have hmod : (2 * (a / 2) + 1) ^ 2 - (2 * (a / 2) + 1) * (2 * k) + 6 * (2 * k) ^ 2 =
        2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) - (2 * (a / 2) + 1) * k + 12 * k ^ 2) + 1 := by ring
    omega
  exact ⟨ha_even, ⟨k, rfl⟩⟩

/-- Multiplicative determinant of left multiplication on `Zeta23 ≅ ℤ²²`. -/
private noncomputable def mulLeftDet : Zeta23 →* ℤ where
  toFun z := LinearMap.det (LinearMap.mulLeft ℤ z)
  map_one' := by
    change LinearMap.det (LinearMap.mulLeft ℤ (1 : Zeta23)) = 1
    rw [LinearMap.mulLeft_one, LinearMap.det_id]
  map_mul' u v := by
    change LinearMap.det (LinearMap.mulLeft ℤ (u * v)) = _
    rw [LinearMap.mulLeft_mul, LinearMap.det_comp]

/-- The ideal `I23Bar = (2, ᾱ)` of `ℤ[ζ₂₃]` is not principal. -/
private theorem I23Bar_not_principal : ∀ x : Zeta23, I23Bar ≠ Ideal.span {x} := by
  intro x hx
  have hsig_span : ∀ k : (ZMod 23)ˣ, (k : ZMod 23) ∈ qr23 →
      Ideal.span {sigmaHom k x} = I23Bar := by
    intro k hk
    have hmap : I23Bar.map (sigmaEquiv k : Zeta23 →+* Zeta23) = I23Bar := by
      rw [I23Bar, Ideal.map_span, Set.image_pair]
      change Ideal.span {sigmaHom k 2, sigmaHom k alphaBarZ} = Ideal.span {2, alphaBarZ}
      rw [map_ofNat, sigmaHom_qr_alphaBarZ k hk]
    rw [← hmap, hx, Ideal.map_span, Set.image_singleton]
    rfl
  let qrUnits : Finset (ZMod 23)ˣ := Finset.univ.filter fun k : (ZMod 23)ˣ ↦ (k : ZMod 23) ∈ qr23
  have hqr_card : qrUnits.card = 11 := by decide
  let y : Zeta23 := ∏ k ∈ qrUnits, sigmaHom k x
  have hy_fix : ∀ k : (ZMod 23)ˣ, (k : ZMod 23) ∈ qr23 → sigmaHom k y = y := by
    intro k hk
    dsimp only [y]
    rw [map_prod]
    have hmul_mem : ∀ l ∈ qrUnits, k * l ∈ qrUnits := by
      intro l hl
      simp only [qrUnits, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have h1 : ∀ a ∈ qr23, ∀ b ∈ qr23, a * b ∈ qr23 := by decide
      exact h1 _ hk _ hl
    refine Finset.prod_nbij (fun l ↦ k * l) hmul_mem
      (fun a _ b _ h ↦ mul_left_cancel h) ?_ (fun l _ ↦ by
        rw [← RingHom.comp_apply, sigmaHom_comp])
    intro b hb
    refine ⟨k⁻¹ * b, ?_, by simp⟩
    have hb' : (b : ZMod 23) ∈ qr23 := (Finset.mem_filter.1 hb).2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinv : ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) ∈ qr23 := by
      have h1 : (k : ZMod 23) * ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      generalize (k : ZMod 23) = a at hk h1
      generalize ((k⁻¹ : (ZMod 23)ˣ) : ZMod 23) = c at h1 ⊢
      revert a c hk h1; decide
    have h1 : ∀ a ∈ qr23, ∀ c ∈ qr23, a * c ∈ qr23 := by decide
    exact h1 _ hinv _ hb'
  obtain ⟨a, b, hy_ab⟩ := mem_Z_add_Z_alpha_of_fixed y hy_fix
  have hx_inj : Function.Injective (LinearMap.mulLeft ℤ x) := by
    have h2 : (2 : Zeta23) ∈ Ideal.span {x} := hx ▸ Ideal.subset_span (by simp)
    rw [Ideal.mem_span_singleton] at h2
    obtain ⟨w, hw⟩ := h2
    intro u v huv
    apply zeta23_mul_two_injective
    calc
      2 * u = w * (x * u) := by rw [hw]; ring
      _ = w * (x * v) := by rw [show x * u = x * v from huv]
      _ = 2 * v := by rw [hw]; ring
  let ex : Zeta23 ≃ₗ[ℤ] (Ideal.span {x}).restrictScalars ℤ :=
    LinearEquiv.ofBijective
      ((LinearMap.mulLeft ℤ x).codRestrict ((Ideal.span {x}).restrictScalars ℤ)
        fun z ↦ Ideal.mem_span_singleton.2 ⟨z, rfl⟩)
      ⟨fun u v h ↦ hx_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
        obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 hz
        exact ⟨u, Subtype.ext rfl⟩⟩
  have hdet_x : (mulLeftDet x).natAbs = 2 ^ 11 := by
    have h1 := Submodule.natAbs_det_equiv ((Ideal.span {x}).restrictScalars ℤ) ex.toAddEquiv
    have h2 : ((Ideal.span {x}).restrictScalars ℤ).subtype ∘ₗ
        AddMonoidHom.toIntLinearMap (ex.toAddEquiv : Zeta23 →+ (Ideal.span {x}).restrictScalars ℤ) =
        LinearMap.mulLeft ℤ x := by
      ext z; rfl
    rw [h2] at h1
    have h3 : Nat.card (Zeta23 ⧸ (Ideal.span {x}).restrictScalars ℤ) =
        Nat.card (Zeta23 ⧸ I23Bar) := by
      rw [hx]; rfl
    exact h1.trans (h3.trans natCard_quotient_I23_and_I23Bar.2)
  have hdet_sigma : ∀ (k : (ZMod 23)ˣ) (z : Zeta23),
      mulLeftDet (sigmaHom k z) = mulLeftDet z := by
    intro k z
    change LinearMap.det (LinearMap.mulLeft ℤ (sigmaHom k z)) =
      LinearMap.det (LinearMap.mulLeft ℤ z)
    let sk : Zeta23 ≃ₗ[ℤ] Zeta23 := (sigmaEquiv k).toIntLinearEquiv
    have hconj : LinearMap.mulLeft ℤ (sigmaHom k z) =
        sk.toLinearMap ∘ₗ LinearMap.mulLeft ℤ z ∘ₗ sk.symm.toLinearMap := by
      apply LinearMap.ext; intro w
      change sigmaHom k z * w = sigmaEquiv k (z * (sigmaEquiv k).symm w)
      rw [map_mul, RingEquiv.apply_symm_apply]
      rfl
    rw [hconj, LinearMap.det_comp, LinearMap.det_comp, mul_comm (LinearMap.det sk.toLinearMap),
      mul_assoc, ← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id, mul_one]
  have hdet_y : mulLeftDet y = (mulLeftDet x) ^ 11 := by
    dsimp only [y]
    rw [map_prod]
    simp only [hdet_sigma, Finset.prod_const, hqr_card]
  let m : ℤ := a ^ 2 - a * b + 6 * b ^ 2
  have hyybar : y * sigmaHom (-1) y = (m : Zeta23) := by
    rw [hy_ab, map_add, map_mul, map_intCast, map_intCast, sigmaHom_neg_one_alphaZ]
    dsimp only [m]
    push_cast
    linear_combination (a : Zeta23) * (b : Zeta23) * alphaZ_add_alphaBarZ +
      (b : Zeta23) ^ 2 * alphaZ_mul_alphaBarZ
  have hdet_m : mulLeftDet (m : Zeta23) = m ^ 22 := by
    change LinearMap.det (LinearMap.mulLeft ℤ (m : Zeta23)) = m ^ 22
    have hsmul : LinearMap.mulLeft ℤ (m : Zeta23) = m • (LinearMap.id : Module.End ℤ Zeta23) := by
      apply LinearMap.ext; intro z; simp [zsmul_eq_mul]
    rw [hsmul, LinearMap.det_smul, LinearMap.det_id, mul_one, zeta23_finrank]
  have hdet_eq : m ^ 22 = (mulLeftDet x) ^ 22 := by
    calc
      m ^ 22 = mulLeftDet (y * sigmaHom (-1) y) := by rw [hyybar, hdet_m]
      _ = mulLeftDet y * mulLeftDet (sigmaHom (-1) y) := map_mul mulLeftDet _ _
      _ = (mulLeftDet y) ^ 2 := by rw [hdet_sigma, sq]
      _ = (mulLeftDet x) ^ 22 := by rw [hdet_y, ← pow_mul]
  have hm_nonneg : 0 ≤ m := by
    have : 4 * m = (2 * a - b) ^ 2 + 23 * b ^ 2 := by dsimp only [m]; ring
    nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hm_eq : m = 2048 := by
    have hnat : m.natAbs ^ 22 = (2 ^ 11) ^ 22 := by
      have h := congrArg Int.natAbs hdet_eq
      rwa [Int.natAbs_pow, Int.natAbs_pow, hdet_x] at h
    have hnat' : m.natAbs = 2 ^ 11 := Nat.pow_left_injective (by norm_num : 22 ≠ 0) hnat
    omega
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := even_of_norm_eq_2048 a b hm_eq
  have hy_in_I23 : y ∈ I23 := by
    rw [hy_ab, ha', hb']
    have h2 : ((2 * a' : ℤ) : Zeta23) + ((2 * b' : ℤ) : Zeta23) * alphaZ =
        ((a' : Zeta23) + (b' : Zeta23) * alphaZ) * 2 := by push_cast; ring
    rw [h2]
    exact I23.mul_mem_left _ (Ideal.subset_span (by simp))
  have hy_span : Ideal.span {y} = I23Bar ^ 11 := by
    dsimp only [y]
    rw [← Ideal.prod_span_singleton]
    have hprod : ∏ k ∈ qrUnits, Ideal.span {sigmaHom k x} = ∏ _k ∈ qrUnits, I23Bar :=
      Finset.prod_congr rfl fun k hk ↦
        hsig_span k (Finset.mem_filter.1 hk).2
    rw [hprod, Finset.prod_const, hqr_card]
  have hcop11 : I23Bar ^ 11 ⊔ I23 = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 I23_sup_I23Bar).symm.pow_left)
  have htop : I23 = ⊤ := by
    have hle : I23Bar ^ 11 ≤ I23 := by
      rw [← hy_span, Ideal.span_singleton_le_iff_mem]
      exact hy_in_I23
    rw [← sup_eq_right.2 hle, hcop11]
  have hcard1 : Nat.card (Zeta23 ⧸ I23) = 1 := by
    rw [htop]
    have : Subsingleton (Zeta23 ⧸ (⊤ : Ideal Zeta23)) := Submodule.Quotient.subsingleton_iff.2 rfl
    exact Nat.card_unique
  have hcard2048 := natCard_quotient_I23_and_I23Bar.1
  omega

/-- `I23Bar` is not stably free over `ℤ[ζ₂₃]`. -/
private theorem I23Bar_not_stablyFree : ¬ Module.IsStablyFree Zeta23 I23Bar := by
  intro hsf
  classical
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod Zeta23 I23Bar
  let bN := Module.Free.chooseBasis Zeta23 N
  let bMN := Module.Free.chooseBasis Zeta23 (I23Bar × N)
  let m := Fintype.card (Module.Free.ChooseBasisIndex Zeta23 N)
  let n := Fintype.card (Module.Free.ChooseBasisIndex Zeta23 (I23Bar × N))
  let eN : N ≃ₗ[Zeta23] (Fin m → Zeta23) :=
    bN.equivFun.trans (LinearEquiv.funCongrLeft Zeta23 Zeta23 (Fintype.equivFin _).symm)
  let eMN : (I23Bar × N) ≃ₗ[Zeta23] (Fin n → Zeta23) :=
    bMN.equivFun.trans (LinearEquiv.funCongrLeft Zeta23 Zeta23 (Fintype.equivFin _).symm)
  have e' : (I23Bar × (Fin m → Zeta23)) ≃ₗ[Zeta23] (Fin n → Zeta23) :=
    ((LinearEquiv.refl Zeta23 I23Bar).prodCongr eN.symm).trans eMN
  have hfinI : Module.finrank ℤ I23Bar = 22 := by
    have hle : Module.finrank ℤ I23Bar ≤ Module.finrank ℤ Zeta23 :=
      Submodule.finrank_le (I23Bar.restrictScalars ℤ)
    have hge : Module.finrank ℤ Zeta23 ≤ Module.finrank ℤ I23Bar := by
      let f : Zeta23 →ₗ[ℤ] I23Bar :=
        { toFun := fun z ↦ ⟨2 * z, by
            rw [mul_comm]; exact I23Bar.mul_mem_left _ (Ideal.subset_span (by simp))⟩
          map_add' := fun u v ↦ by apply Subtype.ext; change 2 * (u + v) = 2 * u + 2 * v; ring
          map_smul' := fun r x ↦ by
            apply Subtype.ext
            change 2 * ((r : ℤ) • x) = (r : ℤ) • (2 * x)
            simp [zsmul_eq_mul]; ring }
      have hinj : Function.Injective f := fun u v h ↦ zeta23_mul_two_injective (congrArg Subtype.val h)
      exact LinearMap.finrank_le_finrank_of_injective hinj
    rw [zeta23_finrank] at hle hge
    omega
  have hrk : Module.finrank ℤ (I23Bar × (Fin m → Zeta23)) = Module.finrank ℤ (Fin n → Zeta23) :=
    (e'.restrictScalars ℤ).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    hfinI, zeta23_finrank] at hrk
  have hn : n = m + 1 := by omega
  let e'' : (Fin (m + 1) → Zeta23) ≃ₗ[Zeta23] (I23Bar × (Fin m → Zeta23)) :=
    (LinearEquiv.funCongrLeft Zeta23 Zeta23 (finCongr hn)).trans e'.symm
  obtain ⟨d, hd⟩ := isPrincipal_of_free_equiv_ideal_prod I23Bar m e''
  exact I23Bar_not_principal d hd

/-- **Non-vanishing of `K̃₀(ℤ[C₂₃])`**: the explicit projective `ℤ[C₂₃]`-module
`c23ProjectiveModule` represents a nonzero element of `ReducedK0 C23Ring`. -/
theorem reducedK0_c23_ne_zero : ReducedK0.mk c23ProjectiveModule ≠ 0 := by
  intro h
  have hmap := congrArg (ReducedK0.map toZeta23) h
  rw [map_zero] at hmap
  change ReducedK0.map toZeta23 (ReducedK0.ofIdempotent c23Idempotent c23Idempotent_sq) = 0 at hmap
  rw [ReducedK0.map_ofIdempotent] at hmap
  have : Module.Finite Zeta23 I23Bar := Module.Finite.equiv c23Idempotent_map_equiv_I23Bar
  have : Module.Projective Zeta23 I23Bar := Module.Projective.of_equiv c23Idempotent_map_equiv_I23Bar
  have hI : ReducedK0.ofModule Zeta23 I23Bar = 0 := by
    have h1 := (ReducedK0.mk_eq_ofModule _).symm.trans hmap
    exact (ReducedK0.ofModule_congr c23Idempotent_map_equiv_I23Bar).symm.trans h1
  exact I23Bar_not_stablyFree ((ReducedK0.ofModule_eq_zero_iff I23Bar).1 hI)

/-- `K̃₀(ℤ[C₂₃])` is nontrivial (unlike `K̃₀(ℤ) = 0`). -/
theorem nontrivial_reducedK0_c23 : Nontrivial (ReducedK0 C23Ring) :=
  ⟨⟨ReducedK0.mk c23ProjectiveModule, 0, reducedK0_c23_ne_zero⟩⟩

end HigherToposTheory
