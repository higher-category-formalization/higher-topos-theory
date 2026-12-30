module

import HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import Mathlib.RingTheory.Valuation.Integers
import all Examples.CalibratedValuationSpectrum

/-!
# A concrete quotient comparison for the 2-adic field

The one-point family consisting of the actual Mathlib additive 2-adic valuation has the
rational-domain topology, and its integral subring supplies the raw comparison on the base.
Every bounded seminorm on the base field extending its own absolute value is that absolute
value, so its actual normalized additive representative is equivalent to the given valuation.
The separated quotient comparison therefore has a concrete instance with all hypotheses met.
-/

open Set Topology Filter
open HigherToposTheory.BoundedSpectrum
open HigherToposTheory.CalibratedValuationSpectrumExamples
open HigherToposTheory.CalibratedValuativeQuotient
open HigherToposTheory.SpectralValuativeQuotient

namespace HigherToposTheory.CalibratedValuativeQuotient.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev K := ℚ_[2]
private abbrev v (_ : PUnit.{1}) : AddValuation K (WithTop ℤ) := rawValuation

private def integral : Subring K := (AddValuation.toValuation rawValuation).integer

private theorem norm_comparisons (a b : K) : rawValuation a ≤ rawValuation b ↔ ‖b‖ ≤ ‖a‖ := by
  by_cases ha : a = 0
  · subst a
    rw [rawValuation.map_zero, top_le_iff, rawValuation.top_iff, norm_zero]
    exact ⟨fun h ↦ by simp [h], fun h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg _))⟩
  by_cases hb : b = 0
  · subst b
    simp [AddValuation.map_zero, norm_nonneg]
  rw [Padic.addValuation.apply ha, Padic.addValuation.apply hb, WithTop.coe_le_coe,
    Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb]
  norm_num only [Nat.cast_ofNat]
  rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff]

private def data : CalibrationData v (RingHom.id K) nnNormHom padicControl where
  π := twoUnit
  small := two_small
  u _ := 1
  parameter_value _ := rawValuation_two
  balls_open _ := raw_balls_open
  parameter_nilpotent := two_topologically_nilpotent
  Aplus := integral
  base_integral a h := by
    change (0 : WithTop ℤ) ≤ rawValuation a
    rw [← rawValuation.map_one]
    have h' := NNReal.coe_le_coe.mpr h
    change ‖a‖ ≤ 1 at h'
    exact (norm_comparisons 1 a).2 (by simpa only [norm_one] using h')
  integral_bound _ _ h := h
  metric_control := padic_dist
  control_one := padic_one
  inverse_bound := padic_inv_bound
  parameter_bound := padic_unit_bound

private theorem rational_topology : (inferInstance : TopologicalSpace PUnit.{1}) =
    RationalValuationTopology.rationalTopology v := Subsingleton.elim _ _

private theorem chain : GenerizationsChain PUnit.{1} := by
  intro x a b ha hb
  have : a = b := Subsingleton.elim _ _
  rw [this]
  exact Or.inl specializes_rfl

private theorem realize (q : Points (RingHom.id K) (fun a : K ↦ (nnNormHom a : ℝ)) padicControl) :
    ∃ x : PUnit.{1}, (v x).IsEquiv (data.rankOneRepresentative q) := by
  refine ⟨PUnit.unit, (additive_isEquiv_iff_le _ _).2 ?_⟩
  intro a b
  rw [data.rankOneRepresentative_le_iff]
  have h (c : K) : q.val c = ‖c‖ := q.property.1.extBase c
  rw [h a, h b]
  exact norm_comparisons a b

/-- The actual separated quotient of this concrete family is homeomorphic to its bounded
seminorm spectrum, via the actual calibrated point. -/
example :
    ∃ e : Space (genericExists_of_quasiSober (X := PUnit.{1})) chain ≃ₜ
      Points (RingHom.id K) (fun a : K ↦ (nnNormHom a : ℝ)) padicControl,
      ∀ a : K, (e (proj (genericExists_of_quasiSober (X := PUnit.{1})) chain PUnit.unit)).val a = ‖a‖ := by
  let H := genericExists_of_quasiSober (X := PUnit.{1})
  refine ⟨data.comparison H chain rational_topology realize, fun a ↦ ?_⟩
  exact (congrArg (fun q : Points (RingHom.id K) (fun c : K ↦ (nnNormHom c : ℝ))
    padicControl ↦ q.val a) (data.comparison_proj H chain rational_topology realize PUnit.unit)).trans
      ((data.point PUnit.unit).property.1.extBase a)

end
end HigherToposTheory.CalibratedValuativeQuotient.Examples
