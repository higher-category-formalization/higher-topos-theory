module

import HigherToposTheory.Chapter7.PadicCohomologyRefinement
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! Actual finite-stage cohomology and the persistent nonzero 2-adic carry class. -/

open CategoryTheory Limits HigherToposTheory.WielandProfiniteSite TopRep

namespace HigherToposTheory.Examples.PadicCohomologyRefinement

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem continuous_integral_orbits (a : integralTrivialRep 2) :
    Continuous (fun g : ℤ_[2] ↦ (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) a) := by
  change Continuous (fun _ : ℤ_[2] ↦ a)
  exact continuous_const

/-- The actual carry class comes from a genuine finite cohomology class that remains
nonzero after every refinement. -/
example : ∃ k : ℕ, ∃ z : continuousCohomology 2 (finiteQuotientTopRep (integralTrivialRep 2) k),
    finiteInflationClassMap (integralTrivialRep 2) k 2 z = carryClass 2 ∧
    z ≠ 0 ∧ ∀ l (h : k ≤ l), finiteRefinementClassMap (integralTrivialRep 2) h 2 z ≠ 0 := by
  obtain ⟨k, z, hz⟩ := exists_finiteInflation_class (integralTrivialRep 2)
    continuous_integral_orbits 2 (carryClass 2)
  refine ⟨k, z, hz, ?_, fun l h hzero ↦ ?_⟩
  · intro h
    exact carryClass_ne_zero 2 (by simpa [h] using hz.symm)
  · have he := ConcreteCategory.congr_hom
      (finiteRefinementClassMap_comp_inflation (integralTrivialRep 2) h 2) z
    change finiteInflationClassMap (integralTrivialRep 2) l 2
        (finiteRefinementClassMap (integralTrivialRep 2) h 2 z) = _ at he
    rw [hzero, hz] at he
    exact carryClass_ne_zero 2 (by simpa using he.symm)

/-- The actual linear inflation cocone is colimiting after forgetting the topology. -/
example : Nonempty (IsColimit ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapCocone
    (finiteCohomologyCocone (integralTrivialRep 2) 2))) :=
  ⟨isColimit_finiteCohomologyModules (integralTrivialRep 2) continuous_integral_orbits 2⟩

end HigherToposTheory.Examples.PadicCohomologyRefinement
