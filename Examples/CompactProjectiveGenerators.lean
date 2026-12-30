module

import HigherToposTheory.Chapter5.CompactProjectiveSpaces

/-!
Examples for HTT Definitions 5.5.8.18 and 5.5.8.23 and Example 5.5.8.24.

The space with two points is a compact projective object of the ∞-category of spaces. The discrete
space on the natural numbers is a coproduct of points, but it is not both compact and projective:
its set of path components would be finite. So the objects which are compact and projective are not
stable under infinite coproducts.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CompactProjectiveGeneratorsExamples

/-- The space with two points is compact and projective. -/
theorem isCompactObject_and_isProjectiveObject_bool :
    IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan (ULift.{u} Bool))) ∧
      IsProjectiveObject (spaces.ofKan (discreteKan (ULift.{u} Bool))) :=
  (isCompactObject_and_isProjectiveObject_spaces_iff _).2 ⟨_, inferInstance, ⟨Iso.refl _⟩⟩

/-- A discrete space is compact and projective only if it is finite. -/
theorem finite_of_isCompactObject_of_isProjectiveObject {A : Type u}
    (h : IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan A)))
    (h' : IsProjectiveObject (spaces.ofKan (discreteKan A))) : Finite A := by
  obtain ⟨B, _, ⟨e⟩⟩ := (isCompactObject_and_isProjectiveObject_spaces_iff _).1 ⟨h, h'⟩
  let i : π₀ (discreteKan A).obj ≃ π₀ (discreteKan B).obj := (spacesπ₀.mapIso e).toEquiv
  exact Finite.of_equiv B
    ((π₀DiscreteKanEquiv B).symm.trans (i.symm.trans (π₀DiscreteKanEquiv A)))

/-- The discrete space on the natural numbers is not both compact and projective. -/
theorem not_isCompactObject_and_isProjectiveObject_nat :
    ¬ (IsCompactObject.{u + 1, u} (spaces.ofKan (discreteKan (ULift.{u} ℕ))) ∧
      IsProjectiveObject (spaces.ofKan (discreteKan (ULift.{u} ℕ)))) := fun h ↦
  not_finite_iff_infinite.2 inferInstance
    (finite_of_isCompactObject_of_isProjectiveObject h.1 h.2)

end CompactProjectiveGeneratorsExamples
