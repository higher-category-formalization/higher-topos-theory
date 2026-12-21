module

import HigherToposTheory

open CategoryTheory CategoryTheory.Limits HigherToposTheory

private def leftMap : Unit ⟶ Bool := ↾fun _ => false
private def rightMap : Unit ⟶ Bool := ↾fun _ => true

private def chosenPair : PushoutCompatibleSubsets leftMap rightMap :=
  ⟨({false}, {true}), by ext x; simp [leftMap, rightMap]⟩

/-- The ordinary Book root gives unique gluing in the caller's pushout square,
with no need to replace either of its given maps by a chosen pushout leg. -/
example {P : Type} {i j : Bool ⟶ P} (h : IsPushout leftMap rightMap i j) :
    ∃! S : Set P, i ⁻¹' S = {false} ∧ j ⁻¹' S = {true} := by
  let e := pushoutSubsetsOrderIso h
  refine ⟨e.symm chosenPair, ⟨?_, ?_⟩, ?_⟩
  · simp [e, chosenPair]
  · simp [e, chosenPair]
  · intro S hS
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · simpa [e, chosenPair] using hS.1
    · simpa [e, chosenPair] using hS.2
