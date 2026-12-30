module

public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Completion of the multivariate polynomial ring in the unit Gauss norm

For a normed commutative ring with an ultrametric norm, the unit-radius Gauss norm on
multivariate polynomials makes its completion a normed commutative ring. Contractive
coefficient maps and variable values of norm at most one extend polynomial evaluation to
this completion; the extension is obtained by the actual Mathlib uniform-space completion
rather than by a supplied restricted-series evaluation.
-/

@[expose] public section

open scoped BigOperators
open Set Topology UniformSpace

namespace HigherToposTheory.GaussPolynomialCompletion

universe u v w

/-- The actual multivariate polynomial ring with a separate type name for its Gauss norm. -/
def GaussPolynomial (A : Type u) (I : Type v) [CommRing A] := MvPolynomial I A

noncomputable instance (A : Type u) (I : Type v) [CommRing A] : CommRing (GaussPolynomial A I) :=
  inferInstanceAs (CommRing (MvPolynomial I A))

section GaussNorm

variable {A : Type u} {I : Type v} [NormedCommRing A] [IsUltrametricDist A]

/-- The unit-radius Gauss norm is Mathlib's Gauss norm of the associated formal power series. -/
noncomputable def gaussNorm (p : MvPolynomial I A) : ℝ :=
  MvPowerSeries.gaussNorm (norm : A → ℝ) (fun _ : I => 1) p

omit [IsUltrametricDist A] in
private theorem hasGaussNorm (p : MvPolynomial I A) :
    MvPowerSeries.HasGaussNorm (norm : A → ℝ) (fun _ : I => 1) (p : MvPowerSeries I A) := by
  classical
  refine ⟨∑ d ∈ p.support, ‖p.coeff d‖, ?_⟩
  rintro _ ⟨d, rfl⟩
  simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.coeff_coe]
  by_cases h : d ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) h
  · rw [MvPolynomial.notMem_support_iff.mp h, norm_zero]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [IsUltrametricDist A] in
theorem gaussNorm_nonneg (p : MvPolynomial I A) : 0 ≤ gaussNorm p :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ norm_nonneg

omit [IsUltrametricDist A] in
theorem gaussNorm_zero : gaussNorm (0 : MvPolynomial I A) = 0 := by
  simp [gaussNorm, MvPowerSeries.gaussNorm_zero]

theorem gaussNorm_add_le_max (p q : MvPolynomial I A) :
    gaussNorm (p + q) ≤ max (gaussNorm p) (gaussNorm q) := by
  simpa only [gaussNorm, MvPolynomial.coe_add] using
    MvPowerSeries.gaussNorm_add_le_max (norm : A → ℝ) (fun _ : I => 1) p q
      (fun _ => zero_le_one) norm_nonneg IsUltrametricDist.isNonarchimedean_norm
      (hasGaussNorm p) (hasGaussNorm q)

theorem gaussNorm_mul_le (p q : MvPolynomial I A) :
    gaussNorm (p * q) ≤ gaussNorm p * gaussNorm q := by
  simpa only [gaussNorm, MvPolynomial.coe_mul] using
    MvPowerSeries.gaussNorm_mul_le (norm : A → ℝ) (fun _ : I => 1) p q
      (fun _ => zero_le_one) norm_nonneg norm_mul_le IsUltrametricDist.isNonarchimedean_norm
      norm_zero (hasGaussNorm p) (hasGaussNorm q)

omit [IsUltrametricDist A] in
theorem gaussNorm_neg (p : MvPolynomial I A) : gaussNorm (-p) = gaussNorm p := by
  unfold gaussNorm
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply (-p), map_neg,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  exact MvPowerSeries.gaussNorm_neg (norm : A → ℝ) (fun _ : I => 1) norm_neg (p : MvPowerSeries I A)

omit [IsUltrametricDist A] in
theorem gaussNorm_eq_zero {p : MvPolynomial I A} (h : gaussNorm p = 0) : p = 0 := by
  have hz : (p : MvPowerSeries I A) = 0 :=
    (MvPowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero norm_nonneg
      (fun _ h => norm_eq_zero.mp h) (fun _ => zero_lt_one) (hasGaussNorm p)).mp h
  exact MvPolynomial.coe_eq_zero_iff.mp hz

/-- The Gauss norm gives a genuine ring norm on multivariate polynomials. -/
noncomputable def gaussRingNorm : RingNorm (GaussPolynomial A I) where
  toFun := fun p => gaussNorm (show MvPolynomial I A from p)
  map_zero' := gaussNorm_zero
  add_le' p q := (gaussNorm_add_le_max p q).trans
    (max_le (le_add_of_nonneg_right (gaussNorm_nonneg q))
      (le_add_of_nonneg_left (gaussNorm_nonneg p)))
  mul_le' := gaussNorm_mul_le
  neg' := gaussNorm_neg
  eq_zero_of_map_eq_zero' _ := gaussNorm_eq_zero

noncomputable instance : NormedCommRing (GaussPolynomial A I) where
  __ := (gaussRingNorm (A := A) (I := I)).toNormedRing
  __ := (inferInstance : CommRing (GaussPolynomial A I))

/-- The Gauss norm is ultrametric. -/
instance : IsUltrametricDist (GaussPolynomial A I) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm gaussNorm_add_le_max

@[simp]
theorem norm_polynomial (p : GaussPolynomial A I) :
    ‖p‖ = gaussNorm (show MvPolynomial I A from p) := rfl

omit [IsUltrametricDist A] in
/-- Every coefficient is bounded by the Gauss norm. -/
theorem norm_coeff_le (p : MvPolynomial I A) (d : I →₀ ℕ) : ‖p.coeff d‖ ≤ gaussNorm p := by
  simpa only [gaussNorm, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one,
    MvPolynomial.coeff_coe] using
    MvPowerSeries.le_gaussNorm _ _ (p : MvPowerSeries I A) (hasGaussNorm p) d

omit [IsUltrametricDist A] in
theorem gaussNorm_monomial (d : I →₀ ℕ) (a : A) :
    gaussNorm (MvPolynomial.monomial d a) = ‖a‖ := by
  classical
  apply le_antisymm
  · unfold gaussNorm MvPowerSeries.gaussNorm
    apply Real.iSup_le _ (norm_nonneg _)
    intro t
    simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
    split_ifs
    · rfl
    · simp
  · simpa using norm_coeff_le (MvPolynomial.monomial d a) d

end GaussNorm

section Completion

/-- The actual completion of the multivariate polynomial ring in its unit Gauss norm. -/
noncomputable abbrev GaussCompletion (A : Type u) (I : Type v) [NormedCommRing A]
    [IsUltrametricDist A] := Completion (GaussPolynomial A I)

/-- Polynomial inclusion into the completed Gauss normed ring. -/
noncomputable def polynomialMap (A : Type u) (I : Type v) [NormedCommRing A]
    [IsUltrametricDist A] : MvPolynomial I A →+* GaussCompletion A I :=
  Completion.coeRingHom (α := GaussPolynomial A I)

/-- The actual coefficients of the Gauss completion. -/
noncomputable def C (A : Type u) (I : Type v) [NormedCommRing A]
    [IsUltrametricDist A] : A →+* GaussCompletion A I :=
  (polynomialMap A I).comp MvPolynomial.C

/-- The actual variables of the Gauss completion. -/
noncomputable def X (A : Type u) {I : Type v} [NormedCommRing A]
    [IsUltrametricDist A] (i : I) : GaussCompletion A I := polynomialMap A I (MvPolynomial.X i)

variable (A : Type u) (I : Type v) [NormedCommRing A] [IsUltrametricDist A]

/-- The completion contains a dense copy of the original polynomials. -/
theorem denseRange_polynomialMap : DenseRange (polynomialMap A I) :=
  Completion.denseRange_coe (α := GaussPolynomial A I)

@[simp]
theorem polynomialMap_C (a : A) : polynomialMap A I (MvPolynomial.C a) = C A I a := rfl

@[simp]
theorem polynomialMap_X (i : I) : polynomialMap A I (MvPolynomial.X i) = X A i := rfl

/-- The polynomial inclusion preserves the Gauss norm. -/
@[simp]
theorem norm_polynomialMap (p : MvPolynomial I A) : ‖polynomialMap A I p‖ = gaussNorm p :=
  Completion.norm_coe (show GaussPolynomial A I from p)

@[simp]
theorem norm_C (a : A) : ‖C A I a‖ = ‖a‖ := by
  rw [← polynomialMap_C, norm_polynomialMap, MvPolynomial.C_apply, gaussNorm_monomial]

/-- The powers of each variable have precisely the norm of the coefficient 1. -/
@[simp]
theorem norm_X_pow (i : I) (n : ℕ) : ‖X A i ^ n‖ = ‖(1 : A)‖ := by
  rw [← polynomialMap_X, ← map_pow, norm_polynomialMap,
    MvPolynomial.X_pow_eq_monomial, gaussNorm_monomial]

/-- Completion preserves the ultrametric inequality for the polynomial norm. -/
instance : IsUltrametricDist (GaussCompletion A I) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  refine Completion.induction_on₂ x y ?_ ?_
  · apply isClosed_le <;> fun_prop
  · intro x y
    simpa only [← Completion.coe_add, Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max x y

end Completion

section Evaluation

variable {A : Type u} {I : Type v} {F : Type w}
  [NormedCommRing A] [NormedCommRing F] [IsUltrametricDist F]

private theorem norm_eval₂_le_of_coeff_bound (e : A →+* F) (r : I → F)
    (he : ∀ a, ‖e a‖ ≤ ‖a‖) (hr : ∀ i, ‖r i‖ ≤ 1)
    (p : MvPolynomial I A) (C : ℝ) (hc : 0 ≤ C)
    (hm : ∀ d, ‖p.coeff d‖ ≤ C) : ‖p.eval₂ e r‖ ≤ C := by
  classical
  have term (d : I →₀ ℕ) : ‖e (p.coeff d) * ∏ i ∈ d.support, r i ^ d i‖ ≤ C := by
    have ht (s : Finset I) (hs : ∀ i ∈ s, 0 < d i) :
        ‖e (p.coeff d) * ∏ i ∈ s, r i ^ d i‖ ≤ C := by
      induction s using Finset.induction_on with
      | empty => simpa using (he (p.coeff d)).trans (hm d)
      | insert i s hi ih =>
        have hd : 0 < d i := hs i (Finset.mem_insert_self _ _)
        have hpow : ‖r i ^ d i‖ ≤ 1 :=
          (norm_pow_le' _ hd).trans (pow_le_one₀ (norm_nonneg _) (hr i))
        rw [Finset.prod_insert hi, mul_left_comm]
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hpow).trans
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
    exact ht d.support (fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
  rw [MvPolynomial.eval₂_eq]
  let t : (I →₀ ℕ) → F := fun d => e (p.coeff d) * ∏ i ∈ d.support, r i ^ d i
  change ‖∑ d ∈ p.support, t d‖ ≤ C
  have hs (s : Finset (I →₀ ℕ)) : ‖∑ d ∈ s, t d‖ ≤ C := by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (term d) ih)
  exact hs p.support

/-- Polynomial evaluation into an ultrametric ring is contractive in the unit Gauss norm,
provided the coefficient map is contractive and all of the evaluation points lie in the unit
ball. -/
theorem norm_eval₂_le (e : A →+* F) (r : I → F)
    (he : ∀ a, ‖e a‖ ≤ ‖a‖) (hr : ∀ i, ‖r i‖ ≤ 1)
    (p : MvPolynomial I A) : ‖p.eval₂ e r‖ ≤ gaussNorm p :=
  norm_eval₂_le_of_coeff_bound e r he hr p _ (gaussNorm_nonneg p) (norm_coeff_le p)

variable [IsUltrametricDist A]
  (e : A →+* F) (r : I → F)
  (he : ∀ a, ‖e a‖ ≤ ‖a‖) (hr : ∀ i, ‖r i‖ ≤ 1)

/-- Polynomial evaluation on the Gauss-normed ring prior to completion. -/
noncomputable def polynomialEval : GaussPolynomial A I →+* F := MvPolynomial.eval₂Hom e r

include he hr in
theorem norm_polynomialEval_le (p : GaussPolynomial A I) :
    ‖polynomialEval e r p‖ ≤ ‖p‖ := norm_eval₂_le e r he hr p

include he hr in
theorem continuous_polynomialEval : Continuous (polynomialEval e r) :=
  AddMonoidHomClass.continuous_of_bound (polynomialEval e r) 1
    (by simpa only [one_mul] using norm_polynomialEval_le e r he hr)

variable [CompleteSpace F]

/-- Contractive evaluation extends to the actual completion of the Gauss-normed
polynomial ring, whenever the target is complete. -/
noncomputable def eval : GaussCompletion A I →+* F :=
  Completion.extensionHom (polynomialEval e r) (continuous_polynomialEval e r he hr)

@[simp]
theorem eval_polynomialMap (p : MvPolynomial I A) :
    eval e r he hr (polynomialMap A I p) = p.eval₂ e r :=
  Completion.extensionHom_coe _ _ _

@[simp]
theorem eval_C (a : A) : eval e r he hr (C A I a) = e a := by
  rw [← polynomialMap_C, eval_polynomialMap, MvPolynomial.eval₂_C]

@[simp]
theorem eval_X (i : I) : eval e r he hr (X A i) = r i := by
  rw [← polynomialMap_X, eval_polynomialMap, MvPolynomial.eval₂_X]

/-- The extended complete-ring evaluation remains contractive by density. -/
theorem norm_eval_le (x : GaussCompletion A I) : ‖eval e r he hr x‖ ≤ ‖x‖ := by
  refine Completion.induction_on x ?_ ?_
  · have hcont : Continuous (eval e r he hr) := Completion.continuous_extension
    exact isClosed_le (continuous_norm.comp hcont) continuous_norm
  · intro p
    let p' : MvPolynomial I A := p
    change ‖eval e r he hr (polynomialMap A I p')‖ ≤ ‖polynomialMap A I p'‖
    rw [eval_polynomialMap, norm_polynomialMap]
    exact norm_eval₂_le e r he hr p'

end Evaluation

end HigherToposTheory.GaussPolynomialCompletion
