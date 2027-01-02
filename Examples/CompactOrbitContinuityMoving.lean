module

import HigherToposTheory.Chapter7.CompactOrbitTests
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Defs

open CategoryTheory Set HigherToposTheory.CompactOrbitTests

namespace HigherToposTheory.CompactOrbitTests.Examples.Moving

private abbrev H := Equiv.Perm (Fin 3)
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
local instance : ContinuousMul H := ⟨continuous_of_discreteTopology⟩

private abbrev U : Subgroup H := MulAction.stabilizer H (0 : Fin 3)
private abbrev a : H := Equiv.swap 0 1
private abbrev b : H := Equiv.swap 1 2

theorem non_normal_control : b ∈ U ∧ a⁻¹ * (b*a) ∉ U := by
  constructor
  · change b 0 = 0
    decide
  · change (a⁻¹ * (b*a)) 0 ≠ 0
    decide

theorem moving_nonnormal_orbit :
    @Continuous H (H ⧸ U) _ ⊥ (fun g : H =>
      (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H) g
        (QuotientGroup.mk a)) ∧
      (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H) b
        (QuotientGroup.mk a) = QuotientGroup.mk (b*a) ∧
      (orbitFunctor U).map (X := SingleObj.star H) (Y := SingleObj.star H) b
        (QuotientGroup.mk a) ≠ QuotientGroup.mk a := by
  refine ⟨continuous_orbitFunctor U (isOpen_discrete _) _, rfl, ?_⟩
  intro h
  change (QuotientGroup.mk (b*a) : H ⧸ U) = QuotientGroup.mk a at h
  exact non_normal_control.2 (QuotientGroup.eq.mp h.symm)

end HigherToposTheory.CompactOrbitTests.Examples.Moving
