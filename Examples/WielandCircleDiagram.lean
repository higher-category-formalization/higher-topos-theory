module

import HigherToposTheory.Chapter7.WielandCircleDiagram

/-! The actual degree-two cover between period-four and period-two circles
in the 2-adic projection tower, with nontrivial translation. -/

noncomputable section

open CategoryTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandCircleDiagram

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual image of the finite quotient projection C₄→C₂ is a
covering of the period-four circle onto the period-two circle. -/
example : IsCoveringMap ((wielandCircleFunctor 2).map (proj (p := 2)
    (by decide : 1 ≤ 2)) : wielandCircle 2 2 → wielandCircle 2 1) :=
  wielandCircleFunctor_map_isCoveringMap _

/-- A real representative 3 modulo period four maps to 1 modulo period two. -/
example : (wielandCircleFunctor 2).map (proj (p := 2) (by decide : 1 ≤ 2))
    ((3 : ℝ) : wielandCircle 2 2) = ((1 : ℝ) : wielandCircle 2 1) := by
  rw [wielandCircleFunctor_map_proj, circleProjection_coe]
  change ((3 : ℝ) : AddCircle ((2 : ℝ) ^ 1)) = ((1 : ℝ) : AddCircle ((2 : ℝ) ^ 1))
  rw [show (3 : ℝ) = 1 + (2 : ℝ) ^ 1 by norm_num]
  exact AddCircle.coe_add_period ((2 : ℝ) ^ 1) (1 : ℝ)

/-- Translation by the nonzero class in the quotient of order two moves
the origin of the actual circle. -/
example : (wielandCircleFunctor 2).map (translate (p := 2) 1 1)
    (0 : wielandCircle 2 1) ≠ (0 : wielandCircle 2 1) := by
  rw [wielandCircleFunctor_map_apply, circleProjection_refl, translate_zero_apply, zero_add]
  intro h
  apply (one_ne_zero : (1 : ZMod 2) ≠ 0)
  exact (circleTranslation_injective (p := 2) 1) (h.trans (map_zero (circleTranslation (p := 2) 1)).symm)

end HigherToposTheory.Examples.WielandCircleDiagram
