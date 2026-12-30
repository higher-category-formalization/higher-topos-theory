module

import HigherToposTheory.Chapter7.PadicSheafInvariantResolution
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The degree-zero comparison on an actual nonzero integral coefficient. -/

open CategoryTheory Limits Opposite TopRep HigherToposTheory.WielandProfiniteSite

noncomputable section

namespace HigherToposTheory.Examples.PadicSheafInvariantResolution

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def coefficient : DiscreteIntegralRep 2 :=
  ⟨integralTrivialRep 2, inferInstance, fun a => by
    change Continuous (fun _ : ℤ_[2] => a)
    exact continuous_const⟩

private abbrev F := (discreteIntegralToAbelianSheaf 2).obj coefficient

/-- The integral unit at the terminal level gives an actual nonzero sheaf
cohomology class, and its actual degree-zero continuous comparison is nonzero. -/
example : ∃ x : Sheaf.H F 0, x ≠ 0 ∧ wielandSheafH0ContinuousEquiv F x ≠ 0 := by
  let i : Sheaf.H F 0 ≃+ F.obj.obj (op ⟨0⟩) :=
    Sheaf.H.equiv₀ F (wielandLevelZeroIsTerminal 2)
  let z : F.obj.obj (op ⟨0⟩) := ⟨(1 : ℤ), by
    apply (mem_kernelFixedSubmodule_iff coefficient.obj 0 _).2
    intro g hg
    rfl⟩
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    change (1 : ℤ) = 0 at he
    exact one_ne_zero he
  refine ⟨i.symm z, ?_, ?_⟩
  · intro h
    apply hz
    simpa using congrArg i h
  · intro h
    apply hz
    have he := (wielandSheafH0ContinuousEquiv F).injective (h.trans (map_zero _).symm)
    simpa using congrArg i he

end HigherToposTheory.Examples.PadicSheafInvariantResolution
