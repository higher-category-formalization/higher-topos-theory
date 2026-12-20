module

import HigherToposTheory.Chapter1.ReedyFiltrationExistence
import Mathlib.CategoryTheory.Category.Preorder

/-! The proper stages of a walking arrow, and the empty filtration. -/

namespace HigherToposTheory.Examples

open CategoryTheory

private abbrev intervalStep :=
  reedyStep (MorphismProperty.isomorphisms (Fin 2)) (⊤ : MorphismProperty (Fin 2))

private theorem intervalStep_iff {a b : Fin 2} : intervalStep a b ↔ a < b := by
  change reedyStep (MorphismProperty.isomorphisms (Fin 2)) ⊤ a b ↔ a < b
  rw [reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, _⟩ | ⟨f, hf⟩⟩
    · exact lt_of_le_of_ne (leOfHom f) hne
    · let : IsIso f := hf
      exact lt_of_le_of_ne (leOfHom (inv f)) hne
  · intro h
    exact ⟨ne_of_lt h, Or.inl ⟨homOfLE h.le, trivial⟩⟩

/-- At the stage adjoining `1`, the union of the earlier stages contains `0` alone. -/
example :
    ∃ (length : Ordinal.{0}) (stage : Fin 2 ≃ Set.Iio length),
      (∀ a, ∃ β : Set.Iio length, stage a ≤ β) ∧
      (∃ γ < stage 1, stage 0 ≤ γ) ∧
      (∃! a, stage a ≤ stage 1 ∧ ¬ ∃ γ < stage 1, stage a ≤ γ) := by
  have h : WellFounded intervalStep :=
    Subrelation.wf (fun h ↦ intervalStep_iff.mp h) wellFounded_lt
  obtain ⟨length, stage, hstage⟩ :=
    (wellFounded_reedyStep_iff_exists_ordinalStages
      (MorphismProperty.isomorphisms (Fin 2)) (⊤ : MorphismProperty (Fin 2))).1 h
  have h01 : stage 0 < stage 1 :=
    hstage (.single (intervalStep_iff.mpr (by decide : (0 : Fin 2) < 1)))
  exact ⟨length, stage, fun a ↦ ⟨stage a, le_rfl⟩,
    (ordinalStages_earlier_iff stage 0 (stage 1)).2 h01,
    ordinalStages_unique_adjoined stage (stage 1)⟩

/-- The existence theorem gives a filtration of length zero on the empty type. -/
example : Nonempty (Empty ≃ Set.Iio (0 : Ordinal.{0})) := by
  have h : WellFounded (fun _ _ : Empty ↦ False) := ⟨fun a ↦ a.elim⟩
  obtain ⟨length, stage, _⟩ := (wellFounded_iff_exists_ordinalStages _).1 h
  have hlength : length = 0 :=
    le_antisymm (le_of_not_gt fun hpos ↦ (stage.symm ⟨0, hpos⟩).elim) zero_le
  subst length
  exact ⟨stage⟩

end HigherToposTheory.Examples
