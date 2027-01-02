module

import Examples.FiniteInvariantStages

open CategoryTheory Limits Set HigherToposTheory.FiniteInvariantStages

namespace HigherToposTheory.FiniteInvariantStages.Examples.Moving

local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩

private def zeroOrbit : Stage manyOrbits := by
  refine ⟨{p | p.1 = 0}, ?_, ?_⟩
  · have h : {p : ℕ × Bool | p.1 = 0} = Set.range (fun b : Bool => (0, b)) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext hp.symm rfl⟩
      · rintro ⟨b, rfl⟩
        rfl
    change ({p : ℕ × Bool | p.1 = 0} : Set (ℕ × Bool)).Finite
    rw [h]
    exact Set.finite_range _
  · intro g p hp
    exact hp

private def zfalse : zeroOrbit.val := ⟨(0, false), rfl⟩
private def ztrue : zeroOrbit.val := ⟨(0, true), rfl⟩

theorem restricted_swap_moves :
    discreteContinuous H (restriction manyOrbits zeroOrbit) ∧
      act (restriction manyOrbits zeroOrbit) (Equiv.swap false true) zfalse = ztrue ∧
      (1, false) ∉ zeroOrbit.val := by
  refine ⟨continuous_restriction manyOrbits zeroOrbit X.property, ?_, ?_⟩
  · apply Subtype.ext
    change (0, Equiv.swap false true false) = (0, true)
    simp
  · change ¬ (1 : ℕ) = 0
    decide

end HigherToposTheory.FiniteInvariantStages.Examples.Moving
