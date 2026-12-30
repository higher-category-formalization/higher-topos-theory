module

import HigherToposTheory.Chapter4.EnrichedRepresentability

/-!
Over `Type`, the constant contravariant functor at a one-element type is represented by a
terminal object. On the walking arrow the target represents it and the source does not.
On the discrete category with two objects no pair represents it.
-/

open CategoryTheory MonoidalCategory HigherToposTheory

namespace EnrichedRepresentabilityExamples

private local instance (C : Type) [Category.{0} C] : EnrichedCategory (Type 0) C :=
  enrichedCategoryTypeOfCategory C

private def pointAction (C : Type) [Category.{0} C] : ContravariantHomAction (Type 0) C where
  obj _ := PUnit
  act _ _ := ↾fun _ ↦ PUnit.unit
  id_act _ := rfl
  comp_act _ _ _ := rfl

private theorem pointAction_isRepresentedBy_iff (C : Type) [Category.{0} C] (c : C)
    (η : 𝟙_ (Type 0) ⟶ PUnit) :
    (pointAction C).IsRepresentedBy (c := c) η ↔ ∀ x : C, Nonempty (Unique (x ⟶ c)) := by
  refine forall_congr' fun x ↦ ?_
  rw [isIso_iff_bijective]
  constructor
  · intro h
    exact ⟨Equiv.unique (Equiv.ofBijective _ h : (x ⟶ c) ≃ PUnit.{1})⟩
  · rintro ⟨u⟩
    exact ⟨fun a b _ ↦ (u.eq_default a).trans (u.eq_default b).symm, fun _ ↦ ⟨u.default, rfl⟩⟩

/-- The target of the walking arrow represents the constant functor. -/
example : (pointAction (Fin 2)).IsRepresentedBy (c := 1) (𝟙 PUnit) :=
  (pointAction_isRepresentedBy_iff _ _ _).2 fun x ↦
    ⟨{ default := homOfLE (Fin.le_last x), uniq := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- The source of the walking arrow does not represent it. -/
example (η : 𝟙_ (Type 0) ⟶ PUnit) : ¬ (pointAction (Fin 2)).IsRepresentedBy (c := 0) η := by
  intro h
  obtain ⟨u⟩ := (pointAction_isRepresentedBy_iff _ _ _).1 h 1
  exact absurd (leOfHom u.default) (by decide)

/-- The constant functor on two isolated objects is not representable. -/
example : ¬ (pointAction (Discrete Bool)).IsRepresentable := by
  rintro ⟨⟨c⟩, η, h⟩
  obtain ⟨u⟩ := (pointAction_isRepresentedBy_iff _ _ _).1 h ⟨!c⟩
  exact (by cases c <;> decide : (!c) ≠ c) (Discrete.eq_of_hom u.default)

end EnrichedRepresentabilityExamples
