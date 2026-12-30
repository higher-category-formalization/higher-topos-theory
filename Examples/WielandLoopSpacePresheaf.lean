module

import HigherToposTheory.Chapter7.WielandLoopSpacePresheaf

/-! Concrete restrictions in the singular loop-space construction. -/

noncomputable section

open CategoryTheory Opposite HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandLoopSpacePresheaf

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The identity map on the period-two circle restricts to the actual period
reduction, taking the real representative 3 to the class of 1. -/
example : (show C(wielandCircle 2 2, wielandCircle 2 1) from
    (circleLoopPresheafTop 2 (TopCat.of (wielandCircle 2 1))).map
      (proj (p := 2) (by decide : 1 ≤ 2)).op (ContinuousMap.id _))
    ((3 : ℝ) : wielandCircle 2 2) = ((1 : ℝ) : wielandCircle 2 1) := by
  change circleProjection (p := 2) (by decide : 1 ≤ 2) ((3 : ℝ) : wielandCircle 2 2) +
    circleTranslation 1 ((proj (p := 2) (by decide : 1 ≤ 2)).toFun 0) = _
  rw [proj_toFun, map_zero, map_zero, add_zero, circleProjection_coe]
  change ((3 : ℝ) : AddCircle ((2 : ℝ) ^ 1)) = ((1 : ℝ) : AddCircle ((2 : ℝ) ^ 1))
  rw [show (3 : ℝ) = 1 + (2 : ℝ) ^ 1 by norm_num]
  exact AddCircle.coe_add_period ((2 : ℝ) ^ 1) (1 : ℝ)

/-- The literal period projection descends uniquely to the identity map on
the smaller circle, via the original presheaf restriction. -/
example : ∃! g : C(wielandCircle 2 1, wielandCircle 2 1),
    (circleLoopPresheafTop 2 (TopCat.of (wielandCircle 2 1))).map
      (proj (p := 2) (by decide : 1 ≤ 2)).op g =
        (⟨circleProjection (p := 2) (by decide : 1 ≤ 2),
          continuous_circleProjection (p := 2) (by decide : 1 ≤ 2)⟩ :
          C(wielandCircle 2 2, wielandCircle 2 1)) := by
  let π : C(wielandCircle 2 2, wielandCircle 2 1) :=
    ⟨circleProjection (p := 2) (by decide : 1 ≤ 2), continuous_circleProjection (by decide : 1 ≤ 2)⟩
  apply (circleLoopPresheafTop_descends_iff (by decide : 1 ≤ 2)
    (TopCat.of (wielandCircle 2 1)) π).1
  intro a
  refine ContinuousMap.ext (fun (x : wielandCircle 2 2) => ?_)
  change circleProjection (p := 2) (by decide : 1 ≤ 2)
    (circleProjection (by rfl : 2 ≤ 2) x + circleTranslation 2 ((translate 2 a.val).toFun 0)) =
      circleProjection (by decide : 1 ≤ 2) x
  rw [circleProjection_refl, translate_zero_apply]
  exact kernel_translation_fixes_projection (p := 2) (by decide : 1 ≤ 2) a.val a.property x

end HigherToposTheory.Examples.WielandLoopSpacePresheaf
