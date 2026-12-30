module

import HigherToposTheory.Chapter7.WielandCircleDeckKernel

/-! A nonidentity translation in the kernel of the degree-two period cover. -/

noncomputable section

open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandCircleDeckKernel

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Translation by 2 moves the period-four origin without changing its
image in the period-two circle. -/
example : ∃ a : ZMod (2 ^ 2), a ≠ 0 ∧
    circleTranslation (p := 2) 2 a ≠ 0 ∧
    circleProjection (p := 2) (by decide : 1 ≤ 2) (circleTranslation 2 a) = 0 := by
  refine ⟨2, by decide, ?_, ?_⟩
  · intro he
    apply (by decide : (2 : ZMod (2 ^ 2)) ≠ 0)
    exact circleTranslation_injective (p := 2) 2 (he.trans (map_zero _).symm)
  · apply (translation_projection_eq_zero_iff (p := 2) (by decide : 1 ≤ 2) 2).2
    decide

/-- The quotient homeomorphism identifies real representatives in the
period-four circle with their representatives in the period-two circle. -/
example : circleProjectionQuotientHomeomorph (p := 2) (by decide : 1 ≤ 2)
    (QuotientAddGroup.mk ((3 : ℝ) : wielandCircle 2 2)) =
      ((1 : ℝ) : wielandCircle 2 1) := by
  rw [circleProjectionQuotientHomeomorph_mk, circleProjection_coe]
  change ((3 : ℝ) : AddCircle ((2 : ℝ) ^ 1)) = ((1 : ℝ) : AddCircle ((2 : ℝ) ^ 1))
  rw [show (3 : ℝ) = 1 + (2 : ℝ) ^ 1 by norm_num]
  exact AddCircle.coe_add_period ((2 : ℝ) ^ 1) (1 : ℝ)

end HigherToposTheory.Examples.WielandCircleDeckKernel
