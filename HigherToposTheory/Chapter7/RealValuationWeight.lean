module

public import HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Order.WithTop

/-!
# Multiplicative real realization and scalar calibration of an additive valuation

A real additive valuation takes values in `WithTop ℝ`, with `⊤` representing the support.
Given a negative rate `k`, the function `t ↦ exp (k * t)` for finite `t`, extended by sending
`⊤` to zero, is an order anti-isomorphism to `ℝ≥0`. Composing it with the additive valuation
produces a nonnegative multiplicative seminorm with the opposite order on comparisons. Its
continuity follows from continuity of the extended additive value, including at the support.

Agreement on a single scalar with nontrivial value, together with order comparisons, determines
the normalized multiplicative values on the base. The integral-subring bound implies the needed
one-sided comparisons for a field by testing a quotient of two scalars.

Adapted from Yonoha's [native handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3763#issuecomment-7977221525)
for Hub #3763, using Mathlib's actual exponential, logarithm and bundled additive valuations. This
gives the scalar and multiplicative parts of the construction needed before HTT 7.3.6.10;
the full affinoid-space and site comparison is separate.
-/

public section

open NNReal Set Topology

namespace HigherToposTheory.RealValuationWeight

/-- Exponentiation at rate `k`, sending the infinite additive value to zero. -/
@[expose]
noncomputable def weight (k : ℝ) : WithTop ℝ → ℝ≥0 :=
  WithTop.recTopCoe 0 (fun t => ⟨Real.exp (k * t), (Real.exp_pos _).le⟩)

@[simp] theorem weight_top (k : ℝ) : weight k ⊤ = 0 := rfl

@[simp] theorem weight_coe (k t : ℝ) :
    (weight k ↑t : ℝ) = Real.exp (k * t) := rfl

theorem weight_add (k : ℝ) (a b : WithTop ℝ) :
    weight k (a + b) = weight k a * weight k b := by
  cases a with
  | top => simp
  | coe a =>
    cases b with
    | top => simp
    | coe b =>
      apply NNReal.coe_injective
      change Real.exp (k * (a + b)) = Real.exp (k * a) * Real.exp (k * b)
      rw [mul_add, Real.exp_add]

theorem weight_zero (k : ℝ) : weight k 0 = 1 := by
  apply NNReal.coe_injective
  change Real.exp (k * 0) = 1
  rw [mul_zero, Real.exp_zero]

theorem weight_strictAnti {k : ℝ} (hk : k < 0) : StrictAnti (weight k) := by
  intro a b h
  cases a with
  | top => exact False.elim (not_top_lt h)
  | coe a =>
    cases b with
    | top => exact Real.exp_pos (k * a)
    | coe b =>
      exact Real.exp_strictMono (mul_lt_mul_of_neg_left (WithTop.coe_lt_coe.mp h) hk)

theorem weight_surj {k : ℝ} (hk : k < 0) : Function.Surjective (weight k) := by
  intro b
  by_cases z : b = 0
  · exact ⟨⊤, z.symm⟩
  have bp : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero z)
  let b' : Ioi (0 : ℝ) := ⟨b, bp⟩
  refine ⟨↑(Real.expOrderIso.symm b' / k), NNReal.coe_injective ?_⟩
  rw [weight_coe, mul_div_cancel₀ _ hk.ne, ← Real.coe_expOrderIso_apply,
    Real.expOrderIso.apply_symm_apply]

/-- The exponential realizes extended additive reals as the reverse-ordered nonnegative reals. -/
noncomputable def weightOrderIso {k : ℝ} (hk : k < 0) : WithTop ℝ ≃o (ℝ≥0)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective _ (weight_strictAnti hk).dual_right (weight_surj hk)

theorem weight_continuous {k : ℝ} (hk : k < 0) : Continuous (weight k) :=
  (weightOrderIso hk).continuous

/-- The rate selected by a positive scalar absolute value. -/
noncomputable def rate (b : ℝ) : ℝ := Real.log b

theorem rate_neg {b : ℝ} (bp : 0 < b) (b1 : b < 1) : rate b < 0 :=
  Real.log_neg bp b1

theorem weight_one_rate {b : ℝ} (bp : 0 < b) : (weight (rate b) (1 : WithTop ℝ) : ℝ) = b := by
  change Real.exp (Real.log b * 1) = b
  rw [mul_one, Real.exp_log bp]

section FromAdditiveValuation

variable {A : Type*} [Ring A] (v : AddValuation A (WithTop ℝ))

/-- The multiplicative real-valued map determined by a bundled extended real additive valuation. -/
@[expose]
noncomputable def normalized (k : ℝ) : A →*₀ ℝ≥0 where
  toFun a := weight k (v a)
  map_zero' := by rw [v.map_zero, weight_top]
  map_one' := by rw [v.map_one, weight_zero]
  map_mul' a b := by rw [v.map_mul, weight_add]

@[simp] theorem normalized_apply (k : ℝ) (a : A) : normalized v k a = weight k (v a) := rfl

theorem normalized_ultra {k : ℝ} (hk : k < 0) (a b : A) :
    normalized v k (a + b) ≤ max (normalized v k a) (normalized v k b) := by
  exact ((weight_strictAnti hk).antitone (v.map_add a b)).trans_eq
    ((weight_strictAnti hk).antitone.map_min)

theorem normalized_comparison {k : ℝ} (hk : k < 0) (a b : A) :
    normalized v k a ≤ normalized v k b ↔ v b ≤ v a :=
  (weight_strictAnti hk).le_iff_ge

theorem normalized_zero_iff {k : ℝ} (hk : k < 0) (a : A) :
    normalized v k a = 0 ↔ v a = ⊤ :=
  (weight_strictAnti hk).injective.eq_iff (a := v a) (b := ⊤)

theorem normalized_continuous [TopologicalSpace A] {k : ℝ} (hk : k < 0)
    (hc : Continuous v) : Continuous (normalized v k) :=
  (weight_continuous hk).comp hc

end FromAdditiveValuation

section ScalarCalibration

variable {M : Type*} [MonoidWithZero M]

/-- A one-sided comparison condition suffices for equality of multiplicative maps when they
already agree on one element of value strictly greater than one. -/
theorem calibrated_ext (f g : M →*₀ ℝ≥0) (e : M) (hc : 1 < f e) (he : g e = f e)
    (ord : ∀ a b, f a ≤ f b → g a ≤ g b) : f = g := by
  have pos : 1 < (f e : ℝ) := hc
  have sep (h k : M →*₀ ℝ≥0) (eq₁ : h e = f e) (eq₂ : k e = f e)
      (a : M) (lt : h a < k a) :
      ∃ b d : M, h b < h d ∧ k d < k b := by
    obtain ⟨n, j, m, _, lo, hi⟩ := BoundedSpectrum.power_cut (h a).property
      (NNReal.coe_lt_coe.mpr lt) pos
    refine ⟨a ^ n * e ^ j, e ^ m, NNReal.coe_lt_coe.mp ?_, NNReal.coe_lt_coe.mp ?_⟩
    · simp only [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, eq₁]
      exact lo
    · simp only [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, eq₂]
      exact hi
  ext a
  apply le_antisymm
  · by_contra! bad
    obtain ⟨b, d, hg, hf⟩ := sep g f he rfl a bad
    exact hg.not_ge (ord _ _ hf.le)
  · by_contra! bad
    obtain ⟨b, d, hf, hg⟩ := sep f g rfl he a bad
    exact hg.not_ge (ord _ _ hf.le)

variable {A K : Type*} [Ring A] [Ring K] (i : K →+* A) (q : A →*₀ ℝ≥0) (rk : K →*₀ ℝ≥0)

/-- Agreement on a single small unit and the scalar comparison imply agreement on the whole
base field or ring. -/
theorem base_agreement (π : Kˣ) (small : rk (↑π : K) < 1)
    (param : q (i ↑π) = rk ↑π)
    (ord : ∀ a b : K, rk a ≤ rk b → q (i a) ≤ q (i b)) :
    q.comp i.toMonoidWithZeroHom = rk := by
  let g := q.comp i.toMonoidWithZeroHom
  have hpos : 0 < rk (↑π : K) := pos_of_ne_zero ((π.isUnit.map rk).ne_zero)
  have big : 1 < rk (↑π⁻¹ : K) := by
    rw [map_units_inv]
    exact (one_lt_inv₀ hpos).mpr small
  have back : g (↑π⁻¹ : K) = rk (↑π⁻¹ : K) := by
    rw [map_units_inv, map_units_inv]
    exact congrArg Inv.inv param
  exact (calibrated_ext rk g (↑π⁻¹ : K) big back ord).symm

end ScalarCalibration

section IntegralSubring

variable {A K G : Type*} [Ring A] [Field K] [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] (i : K →+* A) (rk : K →*₀ ℝ≥0) (v : AddValuation A (WithTop G))

/-- The raw scalar comparison is a consequence of the nonnegative value of integral scalars.
For a nonzero denominator, test the integral scalar `a / b`. -/
theorem base_order_of_integral (Aplus : Subring A)
    (base_integral : ∀ a : K, rk a ≤ 1 → i a ∈ Aplus)
    (hplus : ∀ x ∈ Aplus, (0 : WithTop G) ≤ v x) (a b : K) (hab : rk a ≤ rk b) :
    v (i b) ≤ v (i a) := by
  by_cases hb : b = 0
  · subst b
    rw [map_zero] at hab
    have a0 : a = 0 := (map_eq_zero rk).mp (le_bot_iff.mp hab)
    subst a
    exact le_rfl
  · have db : 0 < rk b := pos_of_ne_zero ((map_ne_zero rk).mpr hb)
    have hc : rk (a / b) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ db).mpr hab
    have ha : i (a / b) * i b = i a := by rw [← map_mul, div_mul_cancel₀ _ hb]
    have hr := hplus _ (base_integral _ hc)
    calc
      v (i b) ≤ v (i (a / b)) + v (i b) := le_add_of_nonneg_left hr
      _ = v (i a) := by rw [← v.map_mul, ha]

end IntegralSubring

end HigherToposTheory.RealValuationWeight
