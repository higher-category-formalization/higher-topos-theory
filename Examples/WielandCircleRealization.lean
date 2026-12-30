module

import HigherToposTheory.Chapter7.WielandCircleRealization

/-! The midpoint of the realized edge represents the nonzero class 2 in the
period-four circle. -/

noncomputable section

open CategoryTheory SSet HigherToposTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandCircleRealization

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The midpoint of the standard simplicial circle's realized edge maps to
the original period-four circle at the class of the real number 2. -/
example : (wielandCircleRealizationIso 2 2).hom
    (toTop.map simplicialCircle_edge (realizedCircleIntervalChart.symm
      ⟨(1 / 2 : ℝ), by norm_num⟩)) = ((2 : ℝ) : wielandCircle 2 2) := by
  change (realizedAdditiveCircleIso ((2 : ℝ) ^ 2) (wielandCircle_period_pos 2)).hom _ = _
  rw [realizedAdditiveCircleIso_hom_edge_apply]
  norm_num
  rfl

/-- This is the actual nonzero finite translation by the order-two kernel element. -/
example : ((2 : ℝ) : wielandCircle 2 2) ≠ 0 := by
  intro h
  have he : circleTranslation (p := 2) 2 (2 : ZMod (2 ^ 2)) = ((2 : ℝ) : wielandCircle 2 2) := by
    simpa using circleTranslation_natCast (p := 2) 2 2
  exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0)
    (circleTranslation_injective (p := 2) 2 ((he.trans h).trans (map_zero _).symm))

end HigherToposTheory.Examples.WielandCircleRealization
