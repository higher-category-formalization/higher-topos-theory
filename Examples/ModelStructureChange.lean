module

import all Examples.DerivedQuillenAdjunction
import all Examples.DerivedQuillenHomotopyCategories
import HigherToposTheory.Chapter4.ModelStructureChange

/-!
The walking arrow `0 ⟶ 1` has two simplicial model structures in which every morphism is a weak
equivalence. In the first one only the isomorphisms are cofibrations, and in the second one only the
isomorphisms are fibrations. The bifibrant objects are `0` for the first structure and `1` for the
second one. So no object is bifibrant for both structures, but the two nerves are equivalent.
The equivalence sends `0` to `1`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory Bifibrant)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Arrow₂ := Disc (Fin 2)

private local instance few : ModelCategory (Underlying (Fin 2)) := allFibrant _

private abbrev many : ModelCategory (Underlying (Fin 2)) := allCofibrant _

private theorem fewModel : IsSimplicialModelCategory.{0} (Underlying (Fin 2)) := by
  have key {A B : Underlying (Fin 2)} {K L : SSet.{0}} (i : A ⟶ B) (j : K ⟶ L) (hi : IsIso i) :
      IsIso (tensorCotensor.pushoutProduct i j) := by
    let Q := Functor.PushoutObjObj.ofHasPushout (tensorCotensor (P := Fin 2)).tensor i j
    change IsIso Q.ι
    apply isIso_of_ge
    change tensorValue (under B) L ≤ under Q.pt
    refine (tensorValue_le_iff _ _ _).2 fun hL ↦ ?_
    exact (leOfHom ((original (Fin 2)).map (inv i))).trans
      (((le_tensorValue_of_nonempty hL _)).trans (leOfHom ((original (Fin 2)).map Q.inr)))
  exact ⟨tensorCotensor, fun _ _ _ _ i j hi _ ↦ ⟨key i j hi.mem⟩,
    fun _ _ _ _ i j hi _ _ ↦ ⟨key i j hi.mem, trivial⟩⟩

private theorem manyModel :
    IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) :=
  ⟨tensorCotensor (P := Fin 2), fun _ _ _ _ _ _ _ _ ↦ ⟨trivial⟩,
    fun _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩

private theorem eq_zero (x : BifibrantCategory Arrow₂) : (show Fin 2 from x.val) = 0 := by
  let a : Underlying (Fin 2) := x.val
  have h : IsIso (initial.to a) := x.property.1.1
  have h₁ : under a ≤ under (⊥_ (Underlying (Fin 2))) :=
    leOfHom ((original (Fin 2)).map (inv (initial.to a)))
  have h₂ : under (⊥_ (Underlying (Fin 2))) ≤ 0 :=
    leOfHom ((original (Fin 2)).map (initial.to ((originalInverse (Fin 2)).obj 0)))
  exact le_antisymm (h₁.trans h₂) (Fin.zero_le _)

private theorem eq_one (x : BifibrantCategory (WithModel Arrow₂ many)) :
    (show Fin 2 from x.val) = 1 := by
  let a : Underlying (Fin 2) := x.val
  have h : IsIso (terminal.from a) := (letI := many; x.property.2.1)
  have h₁ : under (⊤_ (Underlying (Fin 2))) ≤ under a :=
    leOfHom ((original (Fin 2)).map (inv (terminal.from a)))
  have h₂ : 1 ≤ under (⊤_ (Underlying (Fin 2))) :=
    leOfHom ((original (Fin 2)).map (terminal.from ((originalInverse (Fin 2)).obj 1)))
  exact le_antisymm (Fin.le_last _) (h₂.trans h₁)

example : (∀ x : Fin 2, ¬ (Bifibrant Arrow₂ x ∧ Bifibrant (WithModel Arrow₂ many) x)) ∧
    ∃ f : nerve (BifibrantCategory Arrow₂) ⟶ nerve (BifibrantCategory (WithModel Arrow₂ many)),
      categoricalEquivalences f ∧
        ∀ x, (show Fin 2 from (simplicialNerveVertexEquiv _ (f.app (op ⦋0⦌) x)).val) = 1 := by
  refine ⟨fun x h ↦ ?_, ?_⟩
  · exact absurd ((eq_zero ⟨x, h.1⟩).symm.trans (eq_one ⟨x, h.2⟩)) (by decide)
  · obtain ⟨f, hf, -⟩ := exists_nerve_equivalence_of_modelStructures (C := Arrow₂) (I := many)
      fewModel manyModel (fun _ _ _ _ ↦ trivial) rfl
    exact ⟨f, hf, fun x ↦ eq_one _⟩
