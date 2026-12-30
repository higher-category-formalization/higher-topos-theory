module

public import HigherToposTheory.Chapter7.TopologicalValuationCoarsening
public import HigherToposTheory.Chapter7.RealValuationWeight

/-!
# Calibration of an additive valuation into a real-valued seminorm spectrum

A topologically nilpotent parameter with finite raw valuation gives a positive strong order unit
in the additive value group, meaning that every element is bounded above by an integer multiple
of that unit. Normalizing the real coarsening at this parameter and exponentiating at its base
absolute value gives a continuous multiplicative seminorm with the same support. Pairwise weak
order on the base and agreement on the single parameter imply agreement on every scalar. An
integral subring bound supplies the pairwise order on a field by testing quotients of scalars.

The final membership theorem uses the Book's actual `BoundedSpectrum.locus` for the supplied
metric and control, including scalar bounds on the parameter and its inverse. The analytic
space and sheaf comparison preceding [HTT 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
remain separate. Adapted from [Yonoha's released calibration handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3763#issuecomment-7977221525).
-/

@[expose] public section

open Filter NNReal Topology
open HigherToposTheory.NormalizedRealCoarsening HigherToposTheory.RealValuationWeight

universe u v w

namespace HigherToposTheory.CalibratedValuationSpectrum

section Calibration

variable {A : Type u} {K : Type v} {G : Type w} [Ring A] [Ring K]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [TopologicalSpace A]

/-- Calibrate an actual additive valuation using openness of its strict balls and convergence
of the powers of the designated parameter to zero. -/
noncomputable def calibratedAddValuation (v : AddValuation A (WithTop G)) {π : A} {u : G}
    (hπ : v π = ↑u) (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
    (hnil : Tendsto (fun n : ℕ ↦ π ^ n) atTop (𝓝 0)) : AddValuation A (WithTop ℝ) :=
  let h := calibrate_addValuation v hπ hop hnil
  normalizedAddValuation v h.1 h.2

@[simp]
theorem calibratedAddValuation_parameter (v : AddValuation A (WithTop G)) {π : A} {u : G}
    (hπ : v π = ↑u) (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
    (hnil : Tendsto (fun n : ℕ ↦ π ^ n) atTop (𝓝 0)) :
    calibratedAddValuation v hπ hop hnil π = 1 :=
  normalizedAddValuation_parameter v _ _ hπ

variable (v : AddValuation A (WithTop G)) (i : K →+* A) (rk : K →*₀ ℝ≥0)
  (π : Kˣ) {u : G} (vπ : v (i ↑π) = ↑u)
  (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
  (hnil : Tendsto (fun n : ℕ ↦ (i ↑π) ^ n) atTop (𝓝 0))

/-- Convert the calibrated additive valuation to its multiplicative weight, using the base
absolute value of the distinguished unit as the scale. -/
noncomputable def calibratedSeminorm : A →*₀ ℝ≥0 :=
  normalized (calibratedAddValuation v vπ hop hnil) (rate (rk ↑π : ℝ))

private theorem parameter_abs_pos (π : Kˣ) : 0 < rk (↑π : K) :=
  pos_of_ne_zero ((π.isUnit.map rk).ne_zero)

private theorem parameter_rate_neg (small : rk (↑π : K) < 1) : rate (rk ↑π : ℝ) < 0 :=
  rate_neg (NNReal.coe_pos.mpr (parameter_abs_pos rk π)) (NNReal.coe_lt_coe.mpr small)

/-- The actual real multiplicative weight has the prescribed value on the parameter. -/
@[simp]
theorem calibratedSeminorm_parameter : calibratedSeminorm v i rk π vπ hop hnil (i ↑π) = rk ↑π := by
  apply NNReal.coe_injective
  change (weight (rate (rk ↑π : ℝ)) (calibratedAddValuation v vπ hop hnil (i ↑π)) : ℝ) = _
  rw [calibratedAddValuation_parameter]
  exact weight_one_rate (NNReal.coe_pos.mpr (parameter_abs_pos rk π))

variable (small : rk (↑π : K) < 1)

include small

/-- Comparisons of the normalized multiplicative values reverse the comparisons of the
coarsened additive values. Strict raw inequalities need not remain strict after coarsening. -/
theorem calibratedSeminorm_comparison (a b : A) :
    calibratedSeminorm v i rk π vπ hop hnil a ≤ calibratedSeminorm v i rk π vπ hop hnil b ↔
      calibratedAddValuation v vπ hop hnil b ≤ calibratedAddValuation v vπ hop hnil a :=
  normalized_comparison _ (parameter_rate_neg rk π small) a b

/-- The multiplicative zero locus agrees with the support of the raw additive valuation. -/
theorem calibratedSeminorm_zero_iff (a : A) :
    calibratedSeminorm v i rk π vπ hop hnil a = 0 ↔ v a = ⊤ :=
  (normalized_zero_iff _ (parameter_rate_neg rk π small) a).trans
    (normalizedAddValuation_top_iff v _ _ a)

/-- The calibrated real multiplicative seminorm satisfies the nonarchimedean triangle inequality. -/
theorem calibratedSeminorm_ultra (a b : A) :
    calibratedSeminorm v i rk π vπ hop hnil (a+b) ≤
      max (calibratedSeminorm v i rk π vπ hop hnil a) (calibratedSeminorm v i rk π vπ hop hnil b) :=
  normalized_ultra _ (parameter_rate_neg rk π small) a b

/-- Continuity holds on the entire ring, including points in the support. -/
theorem calibratedSeminorm_continuous [IsTopologicalRing A] :
    Continuous (calibratedSeminorm v i rk π vπ hop hnil) :=
  normalized_continuous _ (parameter_rate_neg rk π small)
    (continuous_normalizedAddValuation v _ _ hop)

/-- Agreement on the distinguished scalar, together with the raw weak-order comparison over
all scalars, forces agreement on the entire base ring. -/
theorem calibratedSeminorm_base_agreement
    (rawK : ∀ a b : K, rk a ≤ rk b → v (i b) ≤ v (i a)) :
    (calibratedSeminorm v i rk π vπ hop hnil).comp i.toMonoidWithZeroHom = rk := by
  apply base_agreement i _ rk π small (calibratedSeminorm_parameter v i rk π vπ hop hnil)
  intro a b h
  apply (calibratedSeminorm_comparison v i rk π vπ hop hnil small (i a) (i b)).2
  exact normalizedAddValuation_mono_value v _ _ (rawK a b h)

/-- The calibrated multiplicative map satisfies the actual Book seminorm laws over the entire
base, applying the existing normalized multiplicative-law constructor. -/
theorem calibratedSeminorm_laws
    (rawK : ∀ a b : K, rk a ≤ rk b → v (i b) ≤ v (i a)) : BoundedSpectrum.Laws i (fun c ↦ (rk c : ℝ))
    (fun a ↦ (calibratedSeminorm v i rk π vπ hop hnil a : ℝ)) := by
  let q := calibratedSeminorm v i rk π vπ hop hnil
  refine BoundedSpectrum.Laws.mk_of_mul_one (fun a ↦ (q a).property) ?_ ?_ ?_ ?_ ?_
  · change (q 0 : ℝ) = 0
    simp
  · change (q 1 : ℝ) = 1
    simp
  · intro a b
    change (q (a*b) : ℝ) = (q a : ℝ) * (q b : ℝ)
    rw [map_mul, NNReal.coe_mul]
  · intro a b
    exact NNReal.coe_le_coe.mpr (calibratedSeminorm_ultra v i rk π vπ hop hnil small a b)
  · intro c
    exact congrArg (fun h : K →*₀ ℝ≥0 ↦ (h c : ℝ))
      (calibratedSeminorm_base_agreement v i rk π vπ hop hnil small rawK)


end Calibration

section Integral

variable {A : Type u} {K : Type v} {G : Type w} [Ring A] [Field K]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [TopologicalSpace A]
  (v : AddValuation A (WithTop G)) (i : K →+* A) (rk : K →*₀ ℝ≥0)
  (π : Kˣ) {u : G} (vπ : v (i ↑π) = ↑u)
  (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
  (hnil : Tendsto (fun n : ℕ ↦ (i ↑π) ^ n) atTop (𝓝 0))
  (small : rk (↑π : K) < 1)

include small

/-- If integral base scalars lie in a subring on which the raw additive valuation is nonnegative,
the calibrated weight extends the base absolute value. The comparison of scalars follows from
this bound by taking their quotients. -/
theorem calibratedSeminorm_base_agreement_of_integral (Aplus : Subring A)
    (base_integral : ∀ a : K, rk a ≤ 1 → i a ∈ Aplus)
    (hplus : ∀ x ∈ Aplus, (0 : WithTop G) ≤ v x) :
    (calibratedSeminorm v i rk π vπ hop hnil).comp i.toMonoidWithZeroHom = rk :=
  calibratedSeminorm_base_agreement v i rk π vπ hop hnil small
    (base_order_of_integral i rk v Aplus base_integral hplus)

end Integral

section Spectrum

open BoundedSpectrum

variable {A : Type u} {K : Type v} {G : Type w} [Ring A] [Ring K]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [PseudoMetricSpace A] [IsTopologicalRing A]
  (v : AddValuation A (WithTop G)) (i : K →+* A) (rk : K →*₀ ℝ≥0)
  (π : Kˣ) {u : G} (vπ : v (i ↑π) = ↑u)
  (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
  (hnil : Tendsto (fun n : ℕ ↦ (i ↑π) ^ n) atTop (𝓝 0))
  (small : rk (↑π : K) < 1)
  (rawK : ∀ a b : K, rk a ≤ rk b → v (i b) ≤ v (i a))

include small rawK

/-- Under the usual metric/control and scalar comparison bounds, the calibrated map is a point
of the actual bounded seminorm spectrum. Continuity supplies boundedness through the existing
Book criterion for a normalized multiplicative seminorm. -/
theorem calibratedSeminorm_mem_locus (N : Control A)
    (d : ∀ a b : A, dist a b = N.value (a-b)) (N1 : N.value 1 ≤ 1)
    (s₁ : N.value (i ↑π⁻¹) ≤ (rk ↑π⁻¹ : ℝ))
    (s₂ : N.value (i ↑π) ≤ ((rk ↑π⁻¹ : ℝ≥0) : ℝ)⁻¹) :
    (fun a ↦ (calibratedSeminorm v i rk π vπ hop hnil a : ℝ)) ∈
      locus i (fun c ↦ (rk c : ℝ)) N := by
  let q := calibratedSeminorm v i rk π vπ hop hnil
  let l := calibratedSeminorm_laws v i rk π vπ hop hnil small rawK
  let e := Units.map i.toMonoidHom π⁻¹
  have eq : (q ↑e : ℝ) = (rk ↑π⁻¹ : ℝ) := l.extBase _
  have big : 1 < rk (↑π⁻¹ : K) := by
    rw [map_units_inv]
    exact (one_lt_inv₀ (parameter_abs_pos rk π)).mpr small
  have cont : Continuous (fun a ↦ (q a : ℝ)) :=
    continuous_subtype_val.comp (calibratedSeminorm_continuous v i rk π vπ hop hnil small)
  refine ⟨l, (continuous_iff_bounded l N d N1 e ?_ ?_ ?_).mp cont⟩
  · rw [eq]
    exact NNReal.coe_lt_coe.mpr big
  · rw [eq]
    exact s₁
  · rw [eq]
    change N.value (i ↑(π⁻¹)⁻¹) ≤ _
    simpa only [inv_inv] using s₂

end Spectrum

section IntegralSpectrum

open BoundedSpectrum

variable {A : Type u} {K : Type v} {G : Type w} [Ring A] [Field K]
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [PseudoMetricSpace A] [IsTopologicalRing A]
  (v : AddValuation A (WithTop G)) (i : K →+* A) (rk : K →*₀ ℝ≥0)
  (π : Kˣ) {u : G} (vπ : v (i ↑π) = ↑u)
  (hop : ∀ g : G, IsOpen {x : A | (g : WithTop G) < v x})
  (hnil : Tendsto (fun n : ℕ ↦ (i ↑π) ^ n) atTop (𝓝 0))
  (small : rk (↑π : K) < 1)

include small in
/-- The integral subring bound supplies the scalar-comparison premise of the spectrum membership
statement. Thus the actual calibrated valuation belongs to the bounded spectrum from the
parameter, raw ball openness, integral subring and metric-control assumptions alone. -/
theorem calibratedSeminorm_mem_locus_of_integral (Aplus : Subring A)
    (base_integral : ∀ a : K, rk a ≤ 1 → i a ∈ Aplus)
    (hplus : ∀ x ∈ Aplus, (0 : WithTop G) ≤ v x)
    (N : Control A) (d : ∀ a b : A, dist a b = N.value (a-b)) (N1 : N.value 1 ≤ 1)
    (s₁ : N.value (i ↑π⁻¹) ≤ (rk ↑π⁻¹ : ℝ))
    (s₂ : N.value (i ↑π) ≤ ((rk ↑π⁻¹ : ℝ≥0) : ℝ)⁻¹) :
    (fun a ↦ (calibratedSeminorm v i rk π vπ hop hnil a : ℝ)) ∈ locus i (fun c ↦ (rk c : ℝ)) N :=
  calibratedSeminorm_mem_locus v i rk π vπ hop hnil small
    (base_order_of_integral i rk v Aplus base_integral hplus) N d N1 s₁ s₂

end IntegralSpectrum

end HigherToposTheory.CalibratedValuationSpectrum
