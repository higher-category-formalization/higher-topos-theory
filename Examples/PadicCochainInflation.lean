module

import HigherToposTheory.Chapter7.PadicCochainInflation
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The actual p-adic carry is inflated from a closed finite quotient cochain. -/

open HigherToposTheory.WielandProfiniteSite TopRep

namespace HigherToposTheory.Examples.PadicCochainInflation

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual nonzero homogeneous integral carry has a nonzero closed lift along
an actual finite-stage Mathlib cochain map. -/
example : ∃ k : ℕ, ∃ τ : ((finiteQuotientTopRep (integralTrivialRep 2) k).homogeneousCochains).X 2,
    (finiteInflationCochains (integralTrivialRep 2) k).f 2 τ = homogeneousCarry 2 ∧
    ((finiteQuotientTopRep (integralTrivialRep 2) k).homogeneousCochains.d 2 3) τ = 0 ∧
    τ ≠ 0 := by
  have hA : ∀ a : integralTrivialRep 2,
      Continuous (fun g : ℤ_[2] ↦ (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) a) := by
    intro a
    change Continuous (fun _ : ℤ_[2] ↦ a)
    exact continuous_const
  obtain ⟨k, τ, hτ, hclosed⟩ := exists_finiteInflation_closed (integralTrivialRep 2) hA 2
    (homogeneousCarry 2) homogeneousCarry_closed
  refine ⟨k, τ, hτ, hclosed, ?_⟩
  intro hzero
  apply homogeneousCarry_not_boundary (p := 2)
  refine ⟨0, ?_⟩
  rw [map_zero, ← hτ, hzero, map_zero]

end HigherToposTheory.Examples.PadicCochainInflation
