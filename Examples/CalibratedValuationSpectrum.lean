module

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Normed
import HigherToposTheory.Chapter7.CalibratedValuationSpectrum

/-!
# Calibration of the 2-adic valuation

The usual additive valuation on `ℚ_[2]` is finite on the topologically nilpotent unit `2`
whose powers converge to zero. Its strict balls are open by the normalization formula for
its nonarchimedean absolute value. The calibrated multiplicative seminorm is the usual norm
on the entire field, and the resulting real function belongs to the actual bounded spectrum.
The same construction on a product of two 2-adic fields, using the valuation pulled back by
first projection, gives a point with nonzero support. A separate lexicographic value-group
example verifies that unequal raw values can have equal normalized real values.
-/

open Filter Topology Set
open scoped NNReal

namespace HigherToposTheory.CalibratedValuationSpectrumExamples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev rawValuation : AddValuation ℚ_[2] (WithTop ℤ) := Padic.addValuation

private theorem two_ne_zero : (2 : ℚ_[2]) ≠ 0 := by norm_num

private def twoUnit : ℚ_[2]ˣ := Units.mk0 2 two_ne_zero

private theorem rawValuation_two : rawValuation (twoUnit : ℚ_[2]) = (1 : WithTop ℤ) := by
  change Padic.addValuation (2 : ℚ_[2]) = 1
  rw [Padic.addValuation.apply two_ne_zero]
  exact_mod_cast Padic.valuation_p (p := 2)

private theorem raw_ball_iff (g : ℤ) (x : ℚ_[2]) :
    (g : WithTop ℤ) < rawValuation x ↔ ‖x‖ < (2 : ℝ) ^ (-g) := by
  by_cases hx : x = 0
  · subst x
    simp [AddValuation.map_zero, zpow_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [Padic.addValuation.apply hx, WithTop.coe_lt_coe, Padic.norm_eq_zpow_neg_valuation hx]
    norm_num only [Nat.cast_ofNat]
    rw [zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    exact neg_lt_neg_iff.symm

private theorem raw_balls_open (g : ℤ) :
    IsOpen {x : ℚ_[2] | (g : WithTop ℤ) < rawValuation x} := by
  have h : {x : ℚ_[2] | (g : WithTop ℤ) < rawValuation x} =
      {x : ℚ_[2] | ‖x‖ < (2 : ℝ) ^ (-g)} := by
    ext x
    exact raw_ball_iff g x
  rw [h]
  exact isOpen_lt continuous_norm continuous_const

private theorem two_topologically_nilpotent :
    Tendsto (fun n : ℕ ↦ (twoUnit : ℚ_[2]) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := 2))

private theorem two_small : (nnNormHom : ℚ_[2] →*₀ ℝ≥0) (twoUnit : ℚ_[2]) < 1 := by
  exact_mod_cast Padic.norm_p_lt_one (p := 2)

private theorem raw_order {a b : ℚ_[2]} (h : (nnNormHom : ℚ_[2] →*₀ ℝ≥0) a ≤ nnNormHom b) :
    rawValuation b ≤ rawValuation a := by
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hb : b = 0
  · subst b
    rw [map_zero, nonpos_iff_eq_zero] at h
    exact False.elim (ha (map_eq_zero _ |>.mp h))
  · rw [Padic.addValuation.apply ha, Padic.addValuation.apply hb, WithTop.coe_le_coe]
    have hab : ‖a‖ ≤ ‖b‖ := h
    rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at hab
    norm_num only [Nat.cast_ofNat] at hab
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hab
    exact neg_le_neg_iff.mp hab

private def padicControl : BoundedSpectrum.Control ℚ_[2] where
  value a := ‖a‖
  nonneg := norm_nonneg
  mul_le := norm_mul_le

private theorem padic_dist (a b : ℚ_[2]) :
    dist a b = padicControl.value (a - b) := dist_eq_norm a b

private theorem padic_one : padicControl.value 1 ≤ 1 := norm_one.le

private theorem padic_inv_bound :
    padicControl.value (RingHom.id ℚ_[2] ↑twoUnit⁻¹) ≤
      ((nnNormHom : ℚ_[2] →*₀ ℝ≥0) ↑twoUnit⁻¹ : ℝ) := le_rfl

private theorem padic_unit_bound :
    padicControl.value (RingHom.id ℚ_[2] ↑twoUnit) ≤
      ((nnNormHom : ℚ_[2] →*₀ ℝ≥0) ↑twoUnit⁻¹ : ℝ)⁻¹ := by
  change ‖(twoUnit : ℚ_[2])‖ ≤ ‖(↑twoUnit⁻¹ : ℚ_[2])‖⁻¹
  rw [Units.val_inv_eq_inv_val, norm_inv, inv_inv]

open NormalizedRealCoarsening CalibratedValuationSpectrum

/-- The actual calibration theorem, applied to the bundled 2-adic valuation, produces a positive
cofinal value for the parameter. Here cofinal means bounding every integer by an integer
multiple of the parameter value. -/
example : 0 < (1 : ℤ) ∧ Cofinal (1 : ℤ) :=
  calibrate_addValuation rawValuation rawValuation_two raw_balls_open two_topologically_nilpotent

private def padicCalibrated : ℚ_[2] →*₀ ℝ≥0 :=
  calibratedSeminorm rawValuation (RingHom.id ℚ_[2]) nnNormHom twoUnit
    rawValuation_two raw_balls_open two_topologically_nilpotent

private theorem padicCalibrated_eq_norm (a : ℚ_[2]) : padicCalibrated a = ‖a‖₊ :=
  congrArg (fun f : ℚ_[2] →*₀ ℝ≥0 ↦ f a)
    (calibratedSeminorm_base_agreement rawValuation (RingHom.id ℚ_[2]) nnNormHom twoUnit
      rawValuation_two raw_balls_open two_topologically_nilpotent two_small
      (fun _ _ h ↦ raw_order h))

/-- The calibrated multiplicative seminorm defines an actual point of the bounded spectrum,
with its underlying function the usual 2-adic norm. In particular the parameter has norm `1/2`. -/
example :
    ∃ q : BoundedSpectrum.Points (RingHom.id ℚ_[2]) (fun a ↦ ‖a‖) padicControl,
      (∀ a : ℚ_[2], q.val a = ‖a‖) ∧ q.val 2 = (1 / 2 : ℝ) := by
  have h := calibratedSeminorm_mem_locus rawValuation (RingHom.id ℚ_[2]) nnNormHom twoUnit
    rawValuation_two raw_balls_open two_topologically_nilpotent two_small
    (fun _ _ h ↦ raw_order h) padicControl padic_dist padic_one padic_inv_bound padic_unit_bound
  let q : BoundedSpectrum.Points (RingHom.id ℚ_[2]) (fun a ↦ ‖a‖) padicControl :=
    ⟨fun a ↦ (padicCalibrated a : ℝ), h⟩
  have hnorm (a : ℚ_[2]) : q.val a = ‖a‖ := by
    change (padicCalibrated a : ℝ) = ‖a‖
    exact congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) (padicCalibrated_eq_norm a)
  refine ⟨q, hnorm, ?_⟩
  have hp : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  rw [hnorm, hp]
  norm_num

private abbrev productValuation : AddValuation (ℚ_[2] × ℚ_[2]) (WithTop ℤ) :=
  rawValuation.comap (RingHom.fst ℚ_[2] ℚ_[2])

private theorem product_parameter :
    productValuation (BoundedSpectrum.diagonal ℚ_[2] ↑twoUnit) = (1 : WithTop ℤ) :=
  rawValuation_two

private theorem product_balls_open (g : ℤ) :
    IsOpen {x : ℚ_[2] × ℚ_[2] | (g : WithTop ℤ) < productValuation x} :=
  (raw_balls_open g).preimage continuous_fst

private theorem product_tendsto :
    Tendsto (fun n : ℕ ↦ (BoundedSpectrum.diagonal ℚ_[2] ↑twoUnit) ^ n) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ ((twoUnit : ℚ_[2]), (twoUnit : ℚ_[2])) ^ n) atTop (𝓝 (0, 0))
  simpa using two_topologically_nilpotent.prodMk_nhds two_topologically_nilpotent

private def productNormControl : BoundedSpectrum.Control (ℚ_[2] × ℚ_[2]) where
  value a := ‖a‖
  nonneg := norm_nonneg
  mul_le := norm_mul_le

/-- A valuation on a product has nonzero support. The actual calibrated point of this bounded
spectrum vanishes at the nonzero element `(0,1)` and evaluates `(1,0)` to `1`. -/
example :
    ∃ q : BoundedSpectrum.Points (BoundedSpectrum.diagonal ℚ_[2]) (fun a ↦ ‖a‖)
      productNormControl,
      (0, 1) ≠ (0 : ℚ_[2] × ℚ_[2]) ∧ q.val (0, 1) = 0 ∧ q.val (1, 0) = 1 := by
  let i := BoundedSpectrum.diagonal ℚ_[2]
  let q := calibratedSeminorm productValuation i nnNormHom twoUnit
    product_parameter product_balls_open product_tendsto
  have hraw : ∀ a b : ℚ_[2], nnNormHom a ≤ nnNormHom b → productValuation (i b) ≤ productValuation (i a) :=
    fun _ _ h ↦ raw_order h
  have s₁ : productNormControl.value (i ↑twoUnit⁻¹) ≤ ((nnNormHom : ℚ_[2] →*₀ ℝ≥0) ↑twoUnit⁻¹ : ℝ) := by
    change max ‖(↑twoUnit⁻¹ : ℚ_[2])‖ ‖(↑twoUnit⁻¹ : ℚ_[2])‖ ≤ ‖(↑twoUnit⁻¹ : ℚ_[2])‖
    rw [max_self]
  have s₂ : productNormControl.value (i ↑twoUnit) ≤ ((nnNormHom : ℚ_[2] →*₀ ℝ≥0) ↑twoUnit⁻¹ : ℝ)⁻¹ := by
    change max ‖(↑twoUnit : ℚ_[2])‖ ‖(↑twoUnit : ℚ_[2])‖ ≤ ‖(↑twoUnit⁻¹ : ℚ_[2])‖⁻¹
    rw [max_self]
    exact padic_unit_bound
  have hq := calibratedSeminorm_mem_locus productValuation i nnNormHom twoUnit
    product_parameter product_balls_open product_tendsto two_small hraw productNormControl
    dist_eq_norm (norm_one.le) s₁ s₂
  have hz : q (0, 1) = 0 := by
    apply (calibratedSeminorm_zero_iff productValuation i nnNormHom twoUnit
      product_parameter product_balls_open product_tendsto two_small (0, 1)).2
    change rawValuation 0 = ⊤
    exact rawValuation.map_zero
  have h1 : q (1, 0) = 1 := by
    have heq : q (1, 0) = q 1 := by
      -- Both raw values are the value of the first coordinate 1.
      rfl
    exact heq.trans (map_one q)
  refine ⟨⟨fun a ↦ (q a : ℝ), hq⟩, ?_, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrArg Prod.snd h)
  · exact congrArg NNReal.toReal hz
  · exact congrArg NNReal.toReal h1

/-- Coarsening and extending to `WithTop` does not preserve all raw strict comparisons. -/
example :
    let w := liftTop (coarsen lexUnit_pos lexUnit_cofinal)
    (↑(toLex (0, 0) : ℤ ×ₗ ℤ) : WithTop (ℤ ×ₗ ℤ)) < ↑(toLex (0, 1) : ℤ ×ₗ ℤ) ∧
      w ↑(toLex (0, 0) : ℤ ×ₗ ℤ) = w ↑(toLex (0, 1) : ℤ ×ₗ ℤ) := by
  dsimp only
  constructor
  · exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩))
  · rw [liftTop_coe, liftTop_coe, coarsen_lex, coarsen_lex]

end
end HigherToposTheory.CalibratedValuationSpectrumExamples
