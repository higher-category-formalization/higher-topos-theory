module

import HigherToposTheory.Chapter7.PadicSheafContinuousCohomology
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The integral p-adic carry produces an actual nonzero ordinary sheaf
cohomology class via the all-degree comparison. -/

noncomputable section

open CategoryTheory TopRep HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicSheafContinuousCohomology

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def coefficient : DiscreteIntegralRep 2 :=
  ⟨integralTrivialRep 2, inferInstance, fun a => by
    change Continuous (fun _ : ℤ_[2] => a)
    exact continuous_const⟩

set_option backward.isDefEq.respectTransparency false in
/-- A genuine degree-two ordinary abelian sheaf cohomology class corresponds
to the already checked nonzero continuous integral carry class. -/
example : Nontrivial (Sheaf.H ((discreteIntegralToAbelianSheaf 2).obj coefficient) 2) := by
  let e := discreteIntegralSheafContinuousCohomologyEquiv coefficient 2
  let c : continuousCohomology 2 coefficient.obj := carryClass 2
  refine ⟨⟨e.symm c, 0, ?_⟩⟩
  intro h
  have he := congrArg e h
  change e (e.symm c) = e 0 at he
  rw [AddEquiv.apply_symm_apply, map_zero] at he
  exact carryClass_ne_zero 2 he

end HigherToposTheory.Examples.PadicSheafContinuousCohomology
