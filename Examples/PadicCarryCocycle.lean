module

import HigherToposTheory.Chapter7.PadicCarryCocycle

/-! The genuine continuous integral carry cocycle on the 2-adic integers. -/

open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicCarryCocycle

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The concrete cochain is normalized, satisfies the two-cocycle equation, is nonzero,
and is not the coboundary of any continuous integral one-cochain. -/
example :
    let c := carryCochain 2
    c (1, 1) = 1 ∧
      (∀ g : ℤ_[2], c (0, g) = 0 ∧ c (g, 0) = 0) ∧
      (∀ g h k : ℤ_[2], c (h, k) - c (g + h, k) + c (g, h + k) - c (g, h) = 0) ∧
      ¬ ∃ b : C(ℤ_[2], ℤ), ∀ g h, c (g, h) = b g + b h - b (g + h) := by
  refine ⟨?_, fun g ↦ ⟨carry_zero_left g, carry_zero_right g⟩, carry_cocycle,
    carry_not_coboundary⟩
  change carry (1 : ℤ_[2]) 1 = 1
  norm_num [carry]

end HigherToposTheory.Examples.PadicCarryCocycle
