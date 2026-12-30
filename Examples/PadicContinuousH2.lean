module

import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The actual continuous degree-two cohomology class of the carry for `p = 2`. -/

open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicContinuousH2

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A genuine nonzero element of Mathlib's continuous degree-two cohomology group. -/
example : carryClass 2 ≠ (0 : continuousCohomology 2 (integralTrivialRep 2)) :=
  carryClass_ne_zero 2

example : Nontrivial (continuousCohomology 2 (integralTrivialRep 2)) :=
  nontrivial_continuousH2 2

/-- The homogeneous representative has value one on the successive unit steps. -/
example : (homogeneousCarry 2).val (Multiplicative.ofAdd (0 : ℤ_[2]))
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) = 1 := by
  change carry ((1 : ℤ_[2]) - 0) (2 - 1) = 1
  norm_num [carry]

end HigherToposTheory.Examples.PadicContinuousH2
