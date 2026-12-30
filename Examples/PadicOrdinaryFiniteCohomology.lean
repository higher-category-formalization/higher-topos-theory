module

import HigherToposTheory.Chapter7.PadicOrdinaryFiniteCohomology
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The actual finite cyclic ordinary cohomology stages of the nonzero 2-adic carry class. -/

open CategoryTheory Limits HigherToposTheory.WielandProfiniteSite TopRep

namespace HigherToposTheory.Examples.PadicOrdinaryFiniteCohomology

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem continuous_integral_orbits (a : integralTrivialRep 2) :
    Continuous (fun g : ℤ_[2] ↦ (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) a) := by
  change Continuous (fun _ : ℤ_[2] ↦ a)
  exact continuous_const

/-- The genuine carry class lifts from a nonzero ordinary cyclic group cohomology class
which remains nonzero under every later genuine ordinary transition map. -/
example : ∃ k : ℕ, ∃ z : groupCohomology (ordinaryFiniteRep (integralTrivialRep 2) k) 2,
    ordinaryFiniteInflation (integralTrivialRep 2) k 2 z = carryClass 2 ∧ z ≠ 0 ∧
    ∀ l (h : k ≤ l), ordinaryFiniteClassMap (integralTrivialRep 2) h 2 z ≠ 0 := by
  obtain ⟨k, z, hz⟩ := exists_ordinaryFiniteInflation_class (integralTrivialRep 2)
    continuous_integral_orbits 2 (carryClass 2)
  refine ⟨k, z, hz, ?_, fun l h hzero ↦ ?_⟩
  · intro h
    exact carryClass_ne_zero 2 (by simpa [h] using hz.symm)
  · have he := (ordinaryFiniteInflation_eq_zero_iff (integralTrivialRep 2)
        continuous_integral_orbits k 2 z).mpr ⟨l, h, hzero⟩
    rw [hz] at he
    exact carryClass_ne_zero 2 he

/-- The underlying integral continuous cohomology module is the actual colimit of
its ordinary finite cyclic stages. -/
example : Nonempty (IsColimit (ordinaryFiniteCohomologyCocone (integralTrivialRep 2) 2)) :=
  ⟨isColimit_ordinaryFiniteCohomology (integralTrivialRep 2) continuous_integral_orbits 2⟩

end HigherToposTheory.Examples.PadicOrdinaryFiniteCohomology
