module

import HigherToposTheory.Chapter7.WielandContinuousActions

/-! The two-element translation action on the Mathlib side of the Wieland equivalence. -/

open CategoryTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandContinuousActions

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The representable sheaf of the level-one quotient maps to its actual discrete action. -/
example : Nonempty ((wielandSheafEquivDiscreteAction.{0} 2).functor.obj
    ((wielandTopology 2).yoneda.obj ⟨1⟩) ≅
    toDiscreteAction.obj (quotientContinuousZpSet 2 1)) :=
  ⟨toDiscreteAction.mapIso (yonedaContinuousZpSetIso 2 1)⟩

/-- On the realized Mathlib action of `ℤ_[2]`, translation by one interchanges the two
quotient elements. -/
example :
    let X := toDiscreteAction.obj (quotientContinuousZpSet 2 1)
    let a := (Multiplicative.ofAdd (1 : ℤ_[2]))
    ∃ x y : X.obj.obj.V, x ≠ y ∧ (X.obj.obj.ρ a).asHom x = y ∧
      (X.obj.obj.ρ a).asHom y = x := by
  refine ⟨(0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)), ?_, ?_, ?_⟩
  · change (0 : ZMod (2 ^ 1)) ≠ 1
    decide
  · change PadicInt.toZModPow 1 (1 : ℤ_[2]) + 0 = (1 : ZMod (2 ^ 1))
    rw [map_one, add_zero]
  · change PadicInt.toZModPow 1 (1 : ℤ_[2]) + 1 = (0 : ZMod (2 ^ 1))
    rw [map_one]
    decide

end HigherToposTheory.Examples.WielandContinuousActions
