module

import HigherToposTheory.Chapter7.WielandPeriodColimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Tests for the orientation and torsion hypotheses in the Wieland tower. -/

noncomputable section

open HigherToposTheory HigherToposTheory.WielandProfiniteSite AddCircle
open scoped Topology

namespace WielandPeriodExamples

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (0 < ((2 : ℕ) : ℝ) ^ 1) := ⟨by norm_num⟩

-- The actual transition from period 4 to period 2 doubles winding.
example :
    windingNumber (FundamentalGroup.mapOfEq
      (periodMap 2 (show 1 ≤ 2 by decide)) (periodMap_zero _)
      (positiveCircleClass (((2 : ℕ) : ℝ) ^ 2))) = 2 := by
  rw [periodMap_positiveCircleClass]
  unfold windingNumber
  rw [map_pow]
  change (2 ^ (2 - 1) : ℕ) • windingNumber
    (positiveCircleClass (((2 : ℕ) : ℝ) ^ 1)) = _
  unfold positiveCircleClass
  rw [windingNumber_zsmulLoop]
  norm_num

-- With circle coefficients the image of the generator never dies.
example (k : ℕ) :
    FundamentalGroup.mapOfEq (periodMap 2 (Nat.zero_le k)) (periodMap_zero _)
      (positiveCircleClass (((2 : ℕ) : ℝ) ^ k)) ≠ 1 := by
  rw [periodMap_positiveCircleClass, Nat.sub_zero]
  intro h
  let : Fact (0 < ((2 : ℕ) : ℝ) ^ 0) := ⟨by norm_num⟩
  have he := congrArg windingNumber h
  unfold windingNumber at he
  rw [map_pow, map_one] at he
  change (2 ^ k : ℕ) • windingNumber (positiveCircleClass (((2 : ℕ) : ℝ) ^ 0)) = 0 at he
  unfold positiveCircleClass at he
  rw [windingNumber_zsmulLoop] at he
  simp at he

-- A nonconstant loop with values in the real line meets the torsion hypothesis.
example :
    ∃ f : basedPeriodLoops 2 0 (0 : ℝ), f ≠ constantPeriodLoop 2 0 0 ∧
      ∃ k : ℕ, zerothHomotopyMap (basedPeriodRestriction 2 (0 : ℝ) (Nat.le_add_right 0 k))
        (ZerothHomotopy.mk f) = ZerothHomotopy.mk (constantPeriodLoop 2 (0 + k) 0) := by
  let r : ℝ := ((2 : ℕ) : ℝ) ^ 0
  let f : basedPeriodLoops 2 0 (0 : ℝ) := ⟨⟨fun z ↦ ‖z‖, continuous_norm⟩, by exact norm_zero (E := wielandCircle 2 0)⟩
  refine ⟨f, ?_, basedPeriodRestriction_eventually_constant_component ?_ _⟩
  · intro he
    have h := congrArg (fun g : basedPeriodLoops 2 0 (0 : ℝ) ↦ g.val (↑(r / 2))) he
    change ‖(↑(r / 2) : AddCircle r)‖ = 0 at h
    rw [norm_half_period_eq] at h
    norm_num [r] at h
  · intro γ
    exact ⟨0, HomotopyGroup.pi1EquivFundamentalGroup.injective (Subsingleton.elim _ _)⟩

end WielandPeriodExamples
