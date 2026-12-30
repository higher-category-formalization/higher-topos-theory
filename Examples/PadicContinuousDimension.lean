module

import HigherToposTheory.Chapter7.PadicContinuousDimension

/-! Sharpness of the actual continuous integral cohomology bound for the
3-adic integers. -/

open CategoryTheory TopRep HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicContinuousDimension

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The 3-adic integral carry gives a nonzero H² even though H³ vanishes. -/
example : Nontrivial (continuousCohomology 2 (integralTrivialRep 3)) ∧
    Subsingleton (continuousCohomology 3 (integralTrivialRep 3)) := by
  refine ⟨nontrivial_continuousH2 3, ?_⟩
  apply continuousCohomology_subsingleton_of_three_le (integralTrivialRep 3) _ 3 (by decide)
  intro a
  change Continuous (fun _ : ℤ_[3] ↦ a)
  exact continuous_const

/-- The actual reduction from 3^4 to 3^2 has kernel cardinality nine. -/
example : Nat.card (finiteLevelReductionHom 3 (by decide : 2 ≤ 4)).ker = 9 := by
  rw [card_finiteLevelReductionKer]
  decide

end HigherToposTheory.Examples.PadicContinuousDimension
