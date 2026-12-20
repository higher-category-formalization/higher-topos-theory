module

import HigherToposTheory.Chapter1.ReedyLatchingMatching
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Order.Fin.Basic

/-! The nonidentity arrow of the walking arrow can be made direct or inverse. Its latching
leg in the direct structure and matching leg in the inverse structure are the same original
arrow, through the canonical isomorphisms for singleton diagram shapes. -/

namespace HigherToposTheory.Examples.ReedyLatchingMatching

open CategoryTheory Limits

private def leftMaps (inverse : Bool) : MorphismProperty (Fin 2) :=
  fun a b _ ↦ inverse = true ∨ a = b

private def rightMaps (inverse : Bool) : MorphismProperty (Fin 2) :=
  fun a b _ ↦ inverse = false ∨ a = b

private theorem walksLift {inverse : Bool} {A B S T : Fin 2} {i : A ⟶ B} {p : S ⟶ T}
    (hi : leftMaps inverse i) (hp : rightMaps inverse p) : HasUniqueLiftingProperty i p := by
  apply hasUniqueLiftingProperty_iff.mpr
  intro s t _
  have middle : B ≤ S := by
    cases inverse with
    | false =>
      have e : A = B := by simpa [leftMaps] using hi
      exact e ▸ leOfHom s
    | true =>
      have e : S = T := by simpa [rightMaps] using hp
      exact e.symm ▸ leOfHom t
  exact ⟨homOfLE middle, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

private theorem walksFactorizationSystem (inverse : Bool) :
    IsOrthogonalFactorizationSystem (leftMaps inverse) (rightMaps inverse) where
  hasFactorization := ⟨fun {a b} f ↦ by
    cases inverse with
    | false => exact ⟨⟨a, 𝟙 a, f, Category.id_comp f, Or.inr rfl, Or.inl rfl⟩⟩
    | true => exact ⟨⟨b, f, 𝟙 b, Category.comp_id f, Or.inl rfl, Or.inr rfl⟩⟩⟩
  left_iff {a b} i := by
    refine ⟨fun hi {_ _} _ hp ↦ walksLift hi hp, fun h ↦ ?_⟩
    cases inverse with
    | false =>
      have sq : CommSq (𝟙 a) i i (𝟙 b) := ⟨by simp⟩
      obtain ⟨d, _, _⟩ := hasUniqueLiftingProperty_iff.mp (h i (Or.inl rfl)) sq
      exact Or.inr (le_antisymm (leOfHom i) (leOfHom d))
    | true => exact Or.inl rfl
  right_iff {a b} p := by
    refine ⟨fun hp {_ _} _ hi ↦ walksLift hi hp, fun h ↦ ?_⟩
    cases inverse with
    | false => exact Or.inl rfl
    | true =>
      have sq : CommSq (𝟙 a) p p (𝟙 b) := ⟨by simp⟩
      obtain ⟨d, _, _⟩ := hasUniqueLiftingProperty_iff.mp (h p (Or.inl rfl)) sq
      exact Or.inr (le_antisymm (leOfHom p) (leOfHom d))

private def walkingArrowReedy (inverse : Bool) : ReedyCategory (Fin 2) where
  left := leftMaps inverse
  right := rightMaps inverse
  factorizationSystem := walksFactorizationSystem inverse
  iso_eqToHom f := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := by
    cases inverse with
    | false =>
      refine Subrelation.wf (r := fun a b : Fin 2 ↦ a.val < b.val) ?_ (measure Fin.val).wf
      intro a b h
      rcases reedyStep_iff.mp h with ⟨hne, ⟨f, _⟩ | ⟨_, hg⟩⟩
      · exact (show a < b from lt_of_le_of_ne (leOfHom f) hne)
      · exact (hne (by simpa [leftMaps, eq_comm] using hg)).elim
    | true =>
      refine Subrelation.wf (r := fun a b : Fin 2 ↦ 1 - a.val < 1 - b.val) ?_
        (measure (fun a : Fin 2 ↦ 1 - a.val)).wf
      intro a b h
      rcases reedyStep_iff.mp h with ⟨hne, ⟨_, hf⟩ | ⟨g, _⟩⟩
      · exact (hne (by simpa [rightMaps] using hf)).elim
      · have h : b.val < a.val := (show b < a from lt_of_le_of_ne (leOfHom g) (Ne.symm hne))
        omega

private def walk : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def incoming : (walkingArrowReedy false).LatchingIndex (1 : Fin 2) :=
  ⟨Over.mk walk, Or.inl rfl, by decide⟩

private def outgoing : (walkingArrowReedy true).MatchingIndex (0 : Fin 2) :=
  ⟨Under.mk walk, Or.inl rfl, by decide⟩

private lemma zero_of_ne_one (x : Fin 2) (h : x ≠ 1) : x = 0 := by omega
private lemma one_of_ne_zero (x : Fin 2) (h : x ≠ 0) : x = 1 := by omega

private def incomingTerminal : IsTerminal incoming :=
  IsTerminal.ofUniqueHom
    (fun a ↦ ObjectProperty.homMk
      (Over.homMk (eqToHom (zero_of_ne_one a.obj.left a.property.2)) (Subsingleton.elim _ _)))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Subsingleton.elim _ _)))

private def outgoingInitial : IsInitial outgoing :=
  IsInitial.ofUniqueHom
    (fun a ↦ ObjectProperty.homMk
      (Under.homMk (eqToHom (one_of_ne_zero a.obj.right a.property.2).symm)
        (Subsingleton.elim _ _)))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Subsingleton.elim _ _)))

private noncomputable instance :
    HasColimit ((walkingArrowReedy false).latchingDiagram (𝟭 (Fin 2)) 1) :=
  HasColimit.mk ⟨_, colimitOfDiagramTerminal incomingTerminal _⟩

private noncomputable instance :
    HasLimit ((walkingArrowReedy true).matchingDiagram (𝟭 (Fin 2)) 0) :=
  HasLimit.mk ⟨_, limitOfDiagramInitial outgoingInitial _⟩

private noncomputable def incomingLeg :
    (0 : Fin 2) ≅ (walkingArrowReedy false).latchingObject (𝟭 (Fin 2)) 1 := by
  let F := (walkingArrowReedy false).latchingDiagram (𝟭 (Fin 2)) 1
  change F.obj incoming ≅ colimit F
  letI : IsIso (colimit.ι F incoming) := isIso_ι_of_isTerminal incomingTerminal F
  exact asIso (colimit.ι F incoming)

private noncomputable def outgoingLeg :
    (walkingArrowReedy true).matchingObject (𝟭 (Fin 2)) 0 ≅ (1 : Fin 2) := by
  let F := (walkingArrowReedy true).matchingDiagram (𝟭 (Fin 2)) 0
  change limit F ≅ F.obj outgoing
  letI : IsIso (limit.π F outgoing) := isIso_π_of_isInitial outgoingInitial F
  exact asIso (limit.π F outgoing)

example : incomingLeg.hom ≫ (walkingArrowReedy false).latchingMap (𝟭 (Fin 2)) 1 = walk :=
  (walkingArrowReedy false).latchingMap_ι (𝟭 (Fin 2)) 1 incoming

example : (walkingArrowReedy true).matchingMap (𝟭 (Fin 2)) 0 ≫ outgoingLeg.hom = walk :=
  (walkingArrowReedy true).matchingMap_π (𝟭 (Fin 2)) 0 outgoing

example : IsEmpty ((walkingArrowReedy false).MatchingIndex (0 : Fin 2)) :=
  ⟨fun a ↦ a.property.2 (by simpa [walkingArrowReedy, leftMaps, eq_comm] using a.property.1)⟩

example : IsEmpty ((walkingArrowReedy true).LatchingIndex (1 : Fin 2)) :=
  ⟨fun a ↦ a.property.2 (by simpa [walkingArrowReedy, rightMaps] using a.property.1)⟩

end HigherToposTheory.Examples.ReedyLatchingMatching
