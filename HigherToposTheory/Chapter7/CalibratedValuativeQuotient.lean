module

public import HigherToposTheory.Chapter7.CalibratedValuationSpectrum
public import HigherToposTheory.Chapter7.RankOneAdditiveValuation
public import HigherToposTheory.Chapter7.RankOneRationalTopology
public import HigherToposTheory.Chapter7.RationalValuationTopology
public import HigherToposTheory.Chapter7.SpectralValuativeQuotient

/-!
# Comparison of a family of calibrated valuations with its rank-one spectrum

A family of actual bundled additive valuations of a ring is given its rational-domain topology
by finite lists whose numerators and denominator generate the unit ideal. Under the explicit
calibration assumptions, each valuation determines a bounded real-valued seminorm, with the
whole base absolute value recovered. The map to the pointwise spectrum is continuous: a
strict real comparison implies membership of the corresponding raw rational domain, and
membership implies the weak real comparison.

If the family has a compact, T0, quasi-sober valuative topology (generizations form a chain),
contains representatives of its normalized valuations, and realizes the order of every bounded
rank-one point, the existing maximal-generization quotient is homeomorphic to the actual
pointwise spectrum. The representative conditions concern equivalence of bundled valuations,
not a supplied topological quotient map or bijection. The resulting homeomorphism is induced
by the constructed continuous map. No new adic-space point type is imposed here.

The assumptions on the actual analytic point family and site identification are prerequisites to
be verified for the intended affinoid space in (B2) before [HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802).
The mathematical comparison adapts [Yonoha's released topology handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3759#issuecomment-7976202828)
and [maximality handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3759#issuecomment-7976678835),
using the actual Book normalization, bounded spectrum and separated quotient constructions.
-/

public section

open Set Filter Topology NNReal
open HigherToposTheory.BoundedSpectrum HigherToposTheory.NormalizedRealCoarsening
open HigherToposTheory.CalibratedValuationSpectrum
open HigherToposTheory.RationalValuationTopology
open HigherToposTheory.SpectralValuativeQuotient

universe u v w z

namespace HigherToposTheory.CalibratedValuativeQuotient

/-- Equivalence of bundled additive valuations, expressed in additive order. -/
theorem additive_isEquiv_iff_le {A : Type u} {G : Type v} {H : Type w} [Ring A]
    [LinearOrderedAddCommMonoidWithTop G] [LinearOrderedAddCommMonoidWithTop H]
    (p : AddValuation A G) (q : AddValuation A H) :
    p.IsEquiv q ↔ ∀ a b, p a ≤ p b ↔ q a ≤ q b := by
  change (∀ a b, p b ≤ p a ↔ q b ≤ q a) ↔ _
  exact ⟨fun h a b ↦ h b a, fun h a b ↦ h b a⟩

variable {A : Type u} {K : Type v} {X : Type w} {G : X → Type z}
    [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A]
    [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
    (v : (x : X) → AddValuation A (WithTop (G x)))
    (i : K →+* A) (rk : K →*₀ ℝ≥0) (N : Control A)

/-- Actual calibration hypotheses on the raw family. The common scalar is a small unit whose
image is topologically nilpotent; its raw value is given at each point. Positivity/cofinality and
all scalar comparisons are consequences, rather than additional fields of this structure. -/
structure CalibrationData where
  π : Kˣ
  small : rk (↑π : K) < 1
  u : (x : X) → G x
  parameter_value : ∀ x, v x (i ↑π) = ↑(u x)
  balls_open : ∀ x (g : G x), IsOpen {a : A | (g : WithTop (G x)) < v x a}
  parameter_nilpotent : Tendsto (fun n : ℕ ↦ (i ↑π) ^ n) atTop (𝓝 0)
  Aplus : Subring A
  base_integral : ∀ a : K, rk a ≤ 1 → i a ∈ Aplus
  integral_bound : ∀ x a, a ∈ Aplus → (0 : WithTop (G x)) ≤ v x a
  metric_control : ∀ a b : A, dist a b = N.value (a-b)
  control_one : N.value 1 ≤ 1
  inverse_bound : N.value (i ↑π⁻¹) ≤ (rk ↑π⁻¹ : ℝ)
  parameter_bound : N.value (i ↑π) ≤ ((rk ↑π⁻¹ : ℝ≥0) : ℝ)⁻¹

variable {v i rk N} (D : CalibrationData v i rk N)

namespace CalibrationData

omit [IsTopologicalRing A] in
/-- The value of the parameter is positive at every raw point. -/
theorem positive_unit (x : X) : 0 < D.u x :=
  (calibrate_addValuation (v x) (D.parameter_value x) (D.balls_open x) D.parameter_nilpotent).1

omit [IsTopologicalRing A] in
/-- The parameter's value bounds every raw group element by some integer multiple. -/
theorem cofinal_unit (x : X) : Cofinal (D.u x) :=
  (calibrate_addValuation (v x) (D.parameter_value x) (D.balls_open x) D.parameter_nilpotent).2

/-- The actual calibrated bounded spectrum point of each member of the raw family. -/
noncomputable def point (x : X) : Points i (fun c ↦ (rk c : ℝ)) N :=
  ⟨fun a ↦ (calibratedSeminorm (v x) i rk D.π (D.parameter_value x) (D.balls_open x)
    D.parameter_nilpotent a : ℝ),
    calibratedSeminorm_mem_locus_of_integral (v x) i rk D.π (D.parameter_value x) (D.balls_open x)
      D.parameter_nilpotent D.small D.Aplus D.base_integral (D.integral_bound x)
      N D.metric_control D.control_one D.inverse_bound D.parameter_bound⟩

/-- The normalized additive value at a raw family point. -/
noncomputable def normalizedValue (x : X) (a : A) : WithTop ℝ :=
  normValue v D.u D.positive_unit D.cofinal_unit x a

/-- Scalar calibration gives reverse comparison with the actual normalized additive values. -/
theorem point_le_iff (x : X) (a b : A) :
    (D.point x).val a ≤ (D.point x).val b ↔ D.normalizedValue x b ≤ D.normalizedValue x a :=
  calibratedSeminorm_comparison (v x) i rk D.π (D.parameter_value x) (D.balls_open x)
    D.parameter_nilpotent D.small a b

/-- The bounded point retains the support of the raw valuation. -/
theorem point_zero_iff (x : X) (a : A) : (D.point x).val a = 0 ↔ v x a = ⊤ := by
  change (calibratedSeminorm (v x) i rk D.π (D.parameter_value x) (D.balls_open x)
    D.parameter_nilpotent a : ℝ) = 0 ↔ _
  rw [NNReal.coe_eq_zero]
  exact calibratedSeminorm_zero_iff (v x) i rk D.π (D.parameter_value x)
    (D.balls_open x) D.parameter_nilpotent D.small a

/-- The comparison preserves weak raw inequalities in the reverse direction. -/
theorem point_le_of_raw (x : X) {a b : A} (h : v x b ≤ v x a) :
    (D.point x).val a ≤ (D.point x).val b :=
  (D.point_le_iff x a b).2 (normalizedAddValuation_mono_value (v x)
    (D.positive_unit x) (D.cofinal_unit x) h)

omit [IsTopologicalRing A] in
private theorem inverse_large : 1 < (rk (↑D.π⁻¹ : K) : ℝ) := by
  have hp : 0 < rk (↑D.π : K) := pos_of_ne_zero ((D.π.isUnit.map rk).ne_zero)
  exact_mod_cast (show 1 < rk (↑D.π⁻¹ : K) from by
    rw [map_units_inv]
    exact (one_lt_inv₀ hp).mpr D.small)

variable [TopologicalSpace X]

/-- Continuity into the actual pointwise spectrum for the raw rational-domain topology. The
raw open domain with denominator d and sole numerator b is a valid unit-ideal test whenever
one of b,d is a unit. Strict normalized comparison implies membership; membership implies weak
normalized comparison. The proof does not require reflecting equality of real values. -/
theorem continuous_point (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v) :
    Continuous D.point := by
  apply continuous_to_points_of_sandwich D.point (↑D.π⁻¹ : K) D.π⁻¹.isUnit D.inverse_large
    (D := fun b d ↦ domain v d [b])
  intro b d hunit
  have ha : Admits d [b] := by
    rcases hunit with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact admits_unit (e := e) (by simp)
    · exact admits_unit (e := e) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have ho := isOpen_domain v ha
    rwa [← hTop] at ho
  · intro x hlt
    have hd : v x d ≠ ⊤ := by
      intro h
      have hz := (D.point_zero_iff x d).2 h
      rw [hz] at hlt
      exact (not_lt_of_ge ((D.point x).property.1.nonneg b)) hlt
    have hdb : v x d ≤ v x b := by
      by_contra! h
      exact (not_le_of_gt hlt) (D.point_le_of_raw x h.le)
    exact ⟨hd, by simpa using hdb⟩
  · intro x hx
    exact D.point_le_of_raw x (hx.2 b (by simp))

/-- The actual continuous map produced from the raw valuation family. -/
noncomputable def pointMap (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v) :
    C(X, Points i (fun c ↦ (rk c : ℝ)) N) :=
  ⟨D.point, D.continuous_point hTop⟩

omit [IsTopologicalRing A] in
include D in
/-- Two points of the actual rational topology are topologically inseparable exactly when
their bundled additive valuations are equivalent. -/
theorem inseparable_iff_raw_equiv
    (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v) (x y : X) :
    Inseparable x y ↔ (v x).IsEquiv (v y) := by
  have hxy := specialize_iff_vertical v (Units.map i.toMonoidHom D.π) D.u D.parameter_value
    D.positive_unit D.cofinal_unit x y
  have hyx := specialize_iff_vertical v (Units.map i.toMonoidHom D.π) D.u D.parameter_value
    D.positive_unit D.cofinal_unit y x
  rw [inseparable_iff_specializes_and, hTop, hxy, hyx, additive_isEquiv_iff_le]
  constructor
  · rintro ⟨⟨_, hxy⟩, ⟨_, hyx⟩⟩ a b
    exact ⟨hyx a b, hxy a b⟩
  · intro h
    have hsupport (a : A) : v x a = ⊤ ↔ v y a = ⊤ := by
      have h' := h 0 a
      rwa [(v x).map_zero, (v y).map_zero, top_le_iff, top_le_iff] at h'
    exact ⟨⟨hsupport, fun a b hab ↦ (h a b).2 hab⟩,
      ⟨fun a ↦ (hsupport a).symm, fun a b hab ↦ (h a b).1 hab⟩⟩

variable [T0Space X]

omit [IsTopologicalRing A] in
include D in
/-- In a T0 rational topology, equality of raw comparison relations identifies points. -/
theorem eq_of_raw_order (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
    {x y : X} (h : ∀ a b, v x a ≤ v x b ↔ v y a ≤ v y b) : x = y :=
  ((D.inseparable_iff_raw_equiv hTop x y).2 ((additive_isEquiv_iff_le _ _).2 h)).eq

omit [T0Space X] [IsTopologicalRing A] in
/-- A raw point equivalent to the normalized valuation at x is the actual greatest
generization of x. In particular no maximality or center choice is assumed of the representative. -/
theorem greatest_of_equivalent (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
    (x r : X) (hr : (v r).IsEquiv (normalizedAddValuation (v x) (D.positive_unit x) (D.cofinal_unit x))) :
    r ⤳ x ∧ ∀ y, y ⤳ x → r ⤳ y := by
  have he := (additive_isEquiv_iff_le _ _).1 hr
  have h := rankOne_greatest v (Units.map i.toMonoidHom D.π) D.u D.parameter_value
    D.positive_unit D.cofinal_unit x r he
  rwa [← hTop] at h

omit [TopologicalSpace X] [T0Space X] in
/-- An actual rank-one valuation representative equivalent to the one constructed from a bounded
point realizes that bounded point under calibration. The common scalar determines normalization;
only the weak comparison direction is needed. -/
theorem point_eq_of_realized (r : X) (q : Points i (fun c ↦ (rk c : ℝ)) N)
    (h : ∀ a b, q.val a ≤ q.val b → v r b ≤ v r a) : D.point r = q := by
  symm
  exact eq_of_weakOrder q (D.point r) (↑D.π⁻¹ : K) D.inverse_large
    (fun a b hq ↦ D.point_le_of_raw r (h a b hq))

omit [TopologicalSpace X] [T0Space X] [IsTopologicalRing A] in
private theorem rate_negative : RealValuationWeight.rate (rk ↑D.π : ℝ) < 0 :=
  RealValuationWeight.rate_neg (NNReal.coe_pos.mpr (pos_of_ne_zero ((D.π.isUnit.map rk).ne_zero)))
    (NNReal.coe_lt_coe.mpr D.small)

/-- The literal additive rank-one representative of a bounded point, at the same rate as the
family's calibration. -/
noncomputable def rankOneRepresentative (q : Points i (fun c ↦ (rk c : ℝ)) N) :
    AddValuation A (WithTop ℝ) :=
  rankOneAdditiveValuation q D.rate_negative

omit [TopologicalSpace X] [T0Space X] [IsTopologicalRing A] in
/-- The representative of an actual bounded point has precisely the reverse comparison
relation of its real seminorm. -/
theorem rankOneRepresentative_le_iff (q : Points i (fun c ↦ (rk c : ℝ)) N) (a b : A) :
    D.rankOneRepresentative q a ≤ D.rankOneRepresentative q b ↔ q.val b ≤ q.val a :=
  rankOneAdditiveValuation_le_iff q D.rate_negative a b

omit [TopologicalSpace X] [T0Space X] in
/-- Inverting the exponential normalization at the same rate recovers precisely the family's
normalized additive valuation. -/
theorem rankOneRepresentative_point (x : X) :
    D.rankOneRepresentative (D.point x) = normalizedAddValuation (v x)
      (D.positive_unit x) (D.cofinal_unit x) := by
  ext a
  apply (RealValuationWeight.weight_strictAnti D.rate_negative).injective
  change RealValuationWeight.weight _ (rankOneAdditiveValuation (D.point x) D.rate_negative a) = _
  rw [weight_rankOneAdditiveValuation]
  apply NNReal.coe_injective
  rfl

omit [TopologicalSpace X] [T0Space X] in
/-- The chosen actual raw family realizes every bounded point once it contains a raw valuation
in the equivalence class of its explicitly constructed real rank-one additive representative. -/
theorem point_surjective_of_realization
    (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ r : X,
      (v r).IsEquiv (D.rankOneRepresentative q)) : Function.Surjective D.point := by
  intro q
  obtain ⟨r, hr⟩ := realize q
  refine ⟨r, D.point_eq_of_realized r q ?_⟩
  intro a b hq
  apply ((additive_isEquiv_iff_le _ _).1 hr b a).2
  exact (rankOneAdditiveValuation_le_iff _ _ b a).2 hq

variable (H : GenericExists X) (L : GenerizationsChain X)

/-- Equality of calibrated points identifies their maximal generizations, provided the raw
family contains actual representatives of the normalized valuation orders. The representatives
are proved maximal by the rational specialization criterion, independent of the quotient center. -/
theorem center_eq_of_point_eq (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
    (represent : ∀ x : X, ∃ r : X,
      (v r).IsEquiv (normalizedAddValuation (v x) (D.positive_unit x) (D.cofinal_unit x)))
    (x y : X) (hp : D.point x = D.point y) : center H L x = center H L y := by
  obtain ⟨r, hr⟩ := represent x
  obtain ⟨s, hs⟩ := represent y
  have hx := D.greatest_of_equivalent hTop x r hr
  have hy := D.greatest_of_equivalent hTop y s hs
  rw [← center_unique H L x r hx.1 hx.2, ← center_unique H L y s hy.1 hy.2]
  apply D.eq_of_raw_order hTop
  intro a b
  have hra := (additive_isEquiv_iff_le _ _).1 hr a b
  have hsa := (additive_isEquiv_iff_le _ _).1 hs a b
  exact hra.trans ((D.point_le_iff x b a).symm.trans
    ((by rw [hp] : (D.point x).val b ≤ (D.point x).val a ↔
      (D.point y).val b ≤ (D.point y).val a).trans
      ((D.point_le_iff y b a).trans hsa.symm)))

variable [CompactSpace X]

/-- The actual separated quotient of the raw family is homeomorphic to the actual bounded
spectrum under the stated spectral/valuative and concrete representative conditions. -/
noncomputable def comparison (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
    (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ r : X,
      (v r).IsEquiv (D.rankOneRepresentative q)) :
    Space H L ≃ₜ Points i (fun c ↦ (rk c : ℝ)) N := by
  have represent (x : X) : ∃ r : X,
      (v r).IsEquiv (normalizedAddValuation (v x) (D.positive_unit x) (D.cofinal_unit x)) := by
    obtain ⟨r, hr⟩ := realize (D.point x)
    rw [D.rankOneRepresentative_point x] at hr
    exact ⟨r, hr⟩
  exact homeomorphOfSeparatingSurjective H L (D.pointMap hTop)
    (D.point_surjective_of_realization realize) (fun x y hp ↦
      (proj_eq H L).2 (D.center_eq_of_point_eq H L hTop represent x y hp))

/-- The comparison is induced by the actual calibrated point map on the separated quotient. -/
@[simp] theorem comparison_proj (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)
    (realize : ∀ q : Points i (fun c ↦ (rk c : ℝ)) N, ∃ r : X,
      (v r).IsEquiv (D.rankOneRepresentative q)) (x : X) :
    D.comparison H L hTop realize (proj H L x) = D.point x := by
  unfold comparison
  exact homeomorphOfSeparatingSurjective_proj H L _ _ _ x

end CalibrationData
end HigherToposTheory.CalibratedValuativeQuotient
