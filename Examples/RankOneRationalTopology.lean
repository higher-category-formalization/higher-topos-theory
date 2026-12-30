module

import HigherToposTheory.Chapter7.RankOneRationalTopology
import HigherToposTheory.Chapter7.GaussPolynomialCompletion
import HigherToposTheory.Chapter7.SeminormResidueField
import HigherToposTheory.Chapter7.NormedQuotientSpectrum
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Topology.Order.Lattice

/-!
# A rational locus that is not open in the pointwise topology

For polynomials over the two-adic field with the control given by the unit-radius Gauss norm,
the Gauss seminorms of radius `0 < t < 1` form a pointwise-continuous family. The rational
locus `|X| ≤ |2|` pulls back to precisely the radii `t ≤ 1/2`. Its boundary at `1/2`
witnesses that rational domains need not be open in the pointwise real seminorm spectrum.
The polynomial witnesses extend to the actual unit-radius Gauss completion by evaluation in
the completed residue fields. The same boundary then occurs in the completed spectrum; no
identification with an external adic-space model is needed.
-/

open Set Topology
open HigherToposTheory.BoundedSpectrum

namespace HigherToposTheory.RankOneRationalTopology.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := ℚ_[2]
private abbrev A := Polynomial K

private def av : AbsoluteValue K ℝ := NormedField.toAbsoluteValue K

private theorem av_ultra : IsNonarchimedean av := Padic.nonarchimedean

private def unitGaussControl : Control A where
  value := Polynomial.gaussNorm av 1
  nonneg p := p.gaussNorm_nonneg av zero_le_one
  mul_le p q := (Polynomial.gaussNorm_mul av_ultra zero_lt_one p q).le

private abbrev Radius := Set.Ioo (0 : ℝ) 1

private def point (t : Radius) : Points (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖)
    unitGaussControl := by
  let p := Polynomial.gaussNorm av t.val
  have laws : Laws (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖) p := by
    apply Laws.mk_of_mul_one
    · intro a
      exact a.gaussNorm_nonneg av t.property.1.le
    · exact Polynomial.gaussNorm_zero av t.val
    · change Polynomial.gaussNorm av t.val (Polynomial.C 1) = 1
      rw [Polynomial.gaussNorm_C]
      change ‖(1 : K)‖ = 1
      exact norm_one
    · intro a b
      exact Polynomial.gaussNorm_mul av_ultra t.property.1 a b
    · exact Polynomial.isNonarchimedean_gaussNorm av av_ultra t.property.1.le
    · intro a
      exact Polynomial.gaussNorm_C av t.val a
  refine ⟨p, laws, (bounded_iff_dominated laws unitGaussControl).2 ?_⟩
  intro a
  obtain ⟨i, hi⟩ := a.exists_eq_gaussNorm av t.val
  change a.gaussNorm av t.val ≤ a.gaussNorm av 1
  rw [hi]
  calc
    av (a.coeff i) * t.val ^ i ≤ av (a.coeff i) * (1 : ℝ) ^ i := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ t.property.1.le t.property.2.le _) (av.nonneg _)
    _ ≤ a.gaussNorm av 1 := a.le_gaussNorm av zero_le_one i

private theorem continuous_eval (a : A) : Continuous (fun t : Radius ↦ (point t).val a) := by
  change Continuous (fun t : Radius ↦ a.gaussNorm av t.val)
  unfold Polynomial.gaussNorm
  split_ifs with h
  · exact Continuous.finset_sup'_apply h
      (fun i _ ↦ continuous_const.mul (continuous_subtype_val.pow i))
  · exact continuous_const

private theorem continuous_point : Continuous point :=
  (continuous_pi fun a ↦ continuous_eval a).subtype_mk _

private def denominator : A := Polynomial.C 2

private def numerator (_ : Fin 1) : A := Polynomial.X

private theorem denominator_isUnit : IsUnit denominator :=
  IsUnit.map Polynomial.C (isUnit_iff_ne_zero.2 (by norm_num : (2 : K) ≠ 0))

private theorem unitIdeal : Ideal.span (insert denominator (Set.range numerator)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h : Ideal.span ({denominator} : Set A) = ⊤ :=
    Ideal.span_singleton_eq_top.2 denominator_isUnit
  apply Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  rw [h]
  trivial

private def chart : Set (Points (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖) unitGaussControl) :=
  rationalLocus Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl denominator numerator

private theorem point_mem_chart (t : Radius) : point t ∈ chart ↔ t.val ≤ 1 / 2 := by
  have hd : (point t).val denominator = 1 / 2 := by
    change Polynomial.gaussNorm av t.val (Polynomial.C (2 : K)) = 1 / 2
    rw [Polynomial.gaussNorm_C]
    change ‖(2 : K)‖ = 1 / 2
    rw [show ‖(2 : K)‖ = (2 : ℝ)⁻¹ from Padic.norm_p (p := 2)]
    norm_num
  have hn (i : Fin 1) : (point t).val (numerator i) = t.val := by
    change Polynomial.gaussNorm av t.val (Polynomial.X : A) = t.val
    rw [← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, pow_one]
    change ‖(1 : K)‖ * t.val = t.val
    rw [norm_one, one_mul]
  change (point t).val denominator ≠ 0 ∧ (∀ i, (point t).val (numerator i) ≤
    (point t).val denominator) ↔ _
  rw [hd]
  simp only [hn, ne_eq, show (1/2 : ℝ) ≠ 0 by norm_num, not_false_eq_true, true_and]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private theorem not_open_of_radius_boundary {Y : Type*} [TopologicalSpace Y] {q : Radius → Y}
    (hq : Continuous q) {s : Set Y} (hmem : ∀ t, q t ∈ s ↔ t.val ≤ 1 / 2) :
    ¬ IsOpen s := by
  intro ho
  let t₀ : Radius := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : t₀ ∈ q ⁻¹' s := (hmem _).2 le_rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hq) t₀ hm
  let d : ℝ := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  let t₁ : Radius := ⟨1 / 2 + d, by
    constructor
    · linarith
    · have h : d ≤ 1 / 4 := min_le_right _ _
      linarith⟩
  have hdist : dist t₁ t₀ < ε := by
    change dist (1 / 2 + d : ℝ) (1 / 2) < ε
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    have h : d ≤ ε / 2 := min_le_left _ _
    linarith
  have ht := (hmem t₁).1 (hball hdist)
  change 1 / 2 + d ≤ 1 / 2 at ht
  linarith

/-- An actual rational locus in the normalized bounded seminorm spectrum need not be
open for its pointwise topology, even though the denominator is invertible. -/
private theorem chart_not_open : ¬ IsOpen chart :=
  not_open_of_radius_boundary continuous_point point_mem_chart

private abbrev PointSpace := Points (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖) unitGaussControl

/-- The unit-ideal rational topology has an open subset which is not pointwise-open. -/
example :
    @IsOpen PointSpace (rationalTopology Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl) chart ∧
      ¬ IsOpen chart :=
  ⟨isOpen_rationalLocus (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖) unitGaussControl
    denominator numerator unitIdeal, chart_not_open⟩

/-- The rational topology is strictly finer than the pointwise topology in this example. -/
example :
    @Continuous PointSpace PointSpace
      (rationalTopology Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl) inferInstance id ∧
    ¬ @Continuous PointSpace PointSpace inferInstance
      (rationalTopology Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl) id := by
  constructor
  · apply continuous_id_rationalTopology Polynomial.C (fun a : K ↦ ‖a‖)
      unitGaussControl ((2 : K)⁻¹)
    · exact IsUnit.inv (isUnit_iff_ne_zero.2 (by norm_num : (2 : K) ≠ 0))
    · rw [norm_inv, show ‖(2 : K)‖ = (2 : ℝ)⁻¹ from Padic.norm_p (p := 2), inv_inv]
      norm_num
  · intro h
    have hOpen : @IsOpen PointSpace
        (rationalTopology Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl) chart :=
      isOpen_rationalLocus (Polynomial.C : K →+* A) (fun a : K ↦ ‖a‖) unitGaussControl
        denominator numerator unitIdeal
    exact chart_not_open (@IsOpen.preimage PointSpace PointSpace inferInstance
      (rationalTopology Polynomial.C (fun a : K ↦ ‖a‖) unitGaussControl) id h chart hOpen)

/-! ## The same boundary in the actual completed Gauss algebra -/

open GaussPolynomialCompletion in
private abbrev B := GaussCompletion K (Fin 1)

open GaussPolynomialCompletion

local instance (t : Radius) : IsUltrametricDist (CompletedResidueField (point t)) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (completedResidueField_ultra _)

private theorem point_C (t : Radius) (a : K) : (point t).val (Polynomial.C a) = ‖a‖ :=
  (point t).property.1.extBase a

private theorem point_X (t : Radius) : (point t).val Polynomial.X = t.val := by
  change Polynomial.gaussNorm av t.val (Polynomial.X : A) = t.val
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, pow_one]
  change ‖(1 : K)‖ * t.val = t.val
  rw [norm_one, one_mul]

/-- Evaluation of the completed Gauss algebra in the actual completed residue field of
the polynomial-radius point. -/
private def completionEvaluation (t : Radius) : B →+* CompletedResidueField (point t) :=
  eval ((residueEvaluation (point t)).comp Polynomial.C)
    (fun _ : Fin 1 ↦ residueEvaluation (point t) Polynomial.X)
    (fun a ↦ by rw [RingHom.comp_apply, norm_residueEvaluation, point_C])
    (fun _ ↦ by rw [norm_residueEvaluation, point_X]; exact t.property.2.le)

private theorem completionEvaluation_C (t : Radius) (a : K) :
    completionEvaluation t (C K (Fin 1) a) = residueEvaluation (point t) (Polynomial.C a) := by
  unfold completionEvaluation
  rw [eval_C, RingHom.comp_apply]

private theorem completionEvaluation_X (t : Radius) (i : Fin 1) :
    completionEvaluation t (X K i) = residueEvaluation (point t) Polynomial.X := by
  unfold completionEvaluation
  rw [eval_X]

private theorem completionEvaluation_poly (t : Radius) (m : MvPolynomial (Fin 1) K) :
    completionEvaluation t (polynomialMap K (Fin 1) m) =
      residueEvaluation (point t) (MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X) m) := by
  apply MvPolynomial.hom_eq_hom ((completionEvaluation t).comp (polynomialMap K (Fin 1)))
    ((residueEvaluation (point t)).comp (MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)))
  · ext a
    simp only [RingHom.comp_apply, polynomialMap_C, completionEvaluation_C,
      MvPolynomial.eval₂Hom_C]
  · intro i
    simp only [RingHom.comp_apply, polynomialMap_X, completionEvaluation_X,
      MvPolynomial.eval₂Hom_X']

private def completionPoint (t : Radius) : Points (C K (Fin 1)) (fun a : K ↦ ‖a‖)
    (normControl B) := by
  let p (b : B) := ‖completionEvaluation t b‖
  have laws : Laws (C K (Fin 1)) (fun a : K ↦ ‖a‖) p := by
    apply Laws.mk_of_mul_one
    · intro b
      exact norm_nonneg _
    · simp [p]
    · simp [p]
    · intro a b
      simp [p, norm_mul]
    · intro a b
      simpa only [p, map_add] using
        completedResidueField_ultra (point t) (completionEvaluation t a) (completionEvaluation t b)
    · intro a
      simp only [p, completionEvaluation_C, norm_residueEvaluation, point_C]
  refine ⟨p, laws, (bounded_iff_dominated laws (normControl B)).2 ?_⟩
  intro x
  change ‖completionEvaluation t x‖ ≤ ‖x‖
  unfold completionEvaluation
  exact norm_eval_le _ _ _ _ x

private theorem completionPoint_eval_poly (t : Radius) (m : MvPolynomial (Fin 1) K) :
    (completionPoint t).val (polynomialMap K (Fin 1) m) =
      (point t).val (MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X) m) := by
  change ‖completionEvaluation t (polynomialMap K (Fin 1) m)‖ = _
  rw [completionEvaluation_poly, norm_residueEvaluation]

private theorem completionPoint_lipschitz (t : Radius) (a b : B) :
    dist ((completionPoint t).val a) ((completionPoint t).val b) ≤ dist a b := by
  rw [Real.dist_eq, dist_eq_norm]
  exact (sub_dist (completionPoint t).property.1 a b).trans
    ((bounded_iff_dominated (completionPoint t).property.1 (normControl B)).1
      (completionPoint t).property.2 _)

/-- The evaluation on each completed element is uniformly approximable in every radius by
evaluation on a dense polynomial. This yields continuity in the pointwise topology. -/
private theorem continuous_completionPoint_eval (b : B) :
    Continuous (fun t : Radius ↦ (completionPoint t).val b) := by
  apply Metric.continuous_iff.2
  intro t ε hε
  obtain ⟨m, hm⟩ := (denseRange_polynomialMap K (Fin 1)).exists_dist_lt b (show 0 < ε / 3 by positivity)
  let b' := polynomialMap K (Fin 1) m
  have hp : Continuous (fun t : Radius ↦ (completionPoint t).val b') := by
    simpa only [b', completionPoint_eval_poly] using
      continuous_eval (MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X) m)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 hp t (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have h₁ := completionPoint_lipschitz u b b'
  have h₂ := hc u hu
  have h₃ := completionPoint_lipschitz t b' b
  rw [dist_comm b' b] at h₃
  have h := dist_triangle ((completionPoint u).val b) ((completionPoint u).val b')
    ((completionPoint t).val b)
  have h' := dist_triangle ((completionPoint u).val b') ((completionPoint t).val b')
    ((completionPoint t).val b)
  change dist b b' < ε / 3 at hm
  linarith

private theorem continuous_completionPoint : Continuous completionPoint :=
  (continuous_pi continuous_completionPoint_eval).subtype_mk _

private abbrev CompletionPointSpace := Points (C K (Fin 1)) (fun a : K ↦ ‖a‖) (normControl B)

private def completionDenominator := C K (Fin 1) 2

private def completionNumerator (i : Fin 1) := X K i

private def completionChart : Set CompletionPointSpace :=
  rationalLocus (C K (Fin 1)) (fun a : K ↦ ‖a‖) (normControl B)
    completionDenominator completionNumerator

private theorem completion_unitIdeal :
    Ideal.span (insert completionDenominator (Set.range completionNumerator)) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ (IsUnit.map (C K (Fin 1))
    (isUnit_iff_ne_zero.2 (by norm_num : (2 : K) ≠ 0)))
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem completionPoint_mem_chart (t : Radius) :
    completionPoint t ∈ completionChart ↔ t.val ≤ 1 / 2 := by
  have hd : (completionPoint t).val completionDenominator = 1 / 2 := by
    change ‖completionEvaluation t (C K (Fin 1) (2 : K))‖ = 1 / 2
    rw [completionEvaluation_C, norm_residueEvaluation, point_C]
    rw [show ‖(2 : K)‖ = (2 : ℝ)⁻¹ from Padic.norm_p (p := 2)]
    norm_num
  have hn (i : Fin 1) : (completionPoint t).val (completionNumerator i) = t.val := by
    change ‖completionEvaluation t (X K i)‖ = t.val
    rw [completionEvaluation_X, norm_residueEvaluation, point_X]
  change (completionPoint t).val completionDenominator ≠ 0 ∧
    (∀ i, (completionPoint t).val (completionNumerator i) ≤
      (completionPoint t).val completionDenominator) ↔ _
  rw [hd]
  simp only [hn, ne_eq, show (1/2 : ℝ) ≠ 0 by norm_num, not_false_eq_true, true_and]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- The rational chart with denominator 2 and numerator X on the actual Gauss completion is
open in the rational topology, and fails to be open in the pointwise seminorm topology. -/
example :
    @IsOpen CompletionPointSpace
      (rationalTopology (C K (Fin 1)) (fun a : K ↦ ‖a‖) (normControl B)) completionChart ∧
      ¬ IsOpen completionChart :=
  ⟨isOpen_rationalLocus (C K (Fin 1)) (fun a : K ↦ ‖a‖) (normControl B)
    completionDenominator completionNumerator completion_unitIdeal,
    not_open_of_radius_boundary continuous_completionPoint completionPoint_mem_chart⟩

end

end HigherToposTheory.RankOneRationalTopology.Examples
