module

import HigherToposTheory.Chapter5.FiniteKanComplexLoops
import HigherToposTheory.Chapter1.DiscreteSpaces

/-!
# Compact and noncompact spaces

A discrete space is compact exactly when it is finite. An infinite discrete space is not a
retract of a finite simplicial set in the homotopy category of spaces, and the Kan replacement of
the circle is compact although it has infinitely many nondegenerate simplices.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem finite_discreteKan (A : Type u) [Finite A] :
    SSet.Finite (discreteKan A).obj := by
  have : (discreteKan A).obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun a ↦ ?_
    exact (discreteKan A).obj.σ_mem_degenerate (0 : Fin (n + 1)) a⟩
  refine finite_of_hasDimensionLT _ 1 fun n _ ↦ ?_
  have : Finite ((discreteKan A).obj _⦋n⦌) := inferInstanceAs (Finite A)
  exact Subtype.finite

/-- A discrete space is compact exactly when it has finitely many points. -/
theorem isCompactObject_discreteKan_iff (A : Type u) :
    IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan A)) ↔ Finite A := by
  constructor
  · intro h
    have := finite_π₀_of_isCompactObject_spaces _ h
    exact Finite.of_equiv _ (π₀DiscreteKanEquiv A)
  · intro _
    have := finite_discreteKan A
    exact (isCompactObject_spaces_iff _).2 ⟨_, this, ⟨Retract.refl _⟩⟩

-- The integers are not a retract of a finite simplicial set in the homotopy category of spaces.
example (Y : SSet.{0}) [Y.Finite] :
    IsEmpty (Retract (toKanHomotopyCategory.obj (discreteKan ℤ).obj)
      (toKanHomotopyCategory.obj Y)) :=
  ⟨fun r ↦ not_finite_iff_infinite.2 inferInstance ((isCompactObject_discreteKan_iff ℤ).1
    ((isCompactObject_spaces_iff _).2 ⟨Y, inferInstance, ⟨r⟩⟩))⟩

-- The circle is a compact space which is not itself a finite simplicial set.
example : IsCompactObject.{1, 0} (spaces.ofKan circleKan.{0}) ∧ ¬ circleKan.{0}.obj.Finite := by
  refine ⟨isCompactObject_circleKan, fun h ↦ ?_⟩
  have := circleKan.{0}.property
  exact (isEmpty_retract_circleKan_of_finite_kanComplex circleKan.obj).false (Retract.refl _)

end HigherToposTheory
