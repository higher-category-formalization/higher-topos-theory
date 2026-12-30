module

import HigherToposTheory.Chapter7.DiscreteActionFiniteStages

/-! Wieland's representable and an infinite action in the finite-stage comparison. -/

open CategoryTheory Limits HigherToposTheory.FiniteInvariantStages
  HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.DiscreteActionFiniteStages

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual level-one representable maps to the action functor of the two-element quotient. -/
example : Nonempty ((wielandSheafEquivFiniteStageAction 2).functor.obj
    ((wielandTopology 2).yoneda.obj ⟨1⟩) ≅
    fromMathlibAction.obj (toDiscreteAction.obj (quotientContinuousZpSet 2 1))) :=
  ⟨fromMathlibAction.mapIso (toDiscreteAction.mapIso (yonedaContinuousZpSetIso 2 1))⟩

/-- The action functor sends translation by one to the interchange of the two distinct points. -/
example :
    let X := fromMathlibAction.obj (toDiscreteAction.obj (quotientContinuousZpSet 2 1))
    let a := Multiplicative.ofAdd (1 : ℤ_[2])
    ∃ x y : Carrier X.obj, x ≠ y ∧ act X.obj a x = y ∧ act X.obj a y = x := by
  refine ⟨(0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)), ?_, ?_, ?_⟩
  · change (0 : ZMod (2 ^ 1)) ≠ 1
    decide
  · change PadicInt.toZModPow 1 (1 : ℤ_[2]) + 0 = (1 : ZMod (2 ^ 1))
    rw [map_one, add_zero]
  · change PadicInt.toZModPow 1 (1 : ℤ_[2]) + 1 = (0 : ZMod (2 ^ 1))
    rw [map_one]
    decide

/-- An infinite Mathlib action of the compact group of 2-adic integers is an actual filtered
colimit of finite invariant subactions whose cocone maps are the inclusions. -/
example :
    let X := toDiscreteAction.obj (trivialContinuousZpSet 2 ℕ)
    Infinite X.obj.obj.V ∧ CategoryTheory.IsFiltered (Stage (fromMathlibAction.obj X).obj) ∧
      Nonempty (IsColimit (mathlibFiniteCocone X)) ∧
      ∀ s : Stage (fromMathlibAction.obj X).obj, Finite ((mathlibFiniteStages X).obj s).obj.obj.V := by
  intro X
  refine ⟨?_, inferInstance, ⟨isColimit_mathlibFiniteCocone X⟩,
    fun s ↦ finite_mathlibFiniteStages X s⟩
  change Infinite ℕ
  infer_instance

end HigherToposTheory.Examples.DiscreteActionFiniteStages
