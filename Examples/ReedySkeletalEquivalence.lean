module

import HigherToposTheory.Chapter1.ReedySkeletalEquivalence
import Mathlib.CategoryTheory.CodiscreteCategory

/-! The codiscrete category on two objects is equivalent to the point, but has no Reedy
structure. A second presentation of the point does carry the transported structure. -/

namespace HigherToposTheory.Examples

open CategoryTheory

private abbrev Point := Codiscrete (PUnit : Type)

private def pointReedy : ReedyCategory Point where
  left := ⊤
  right := ⊤
  factorizationSystem := by
    have lifts {A B X Y : Point} (i : A ⟶ B) (p : X ⟶ Y) :
        HasUniqueLiftingProperty i p := by
      rw [hasUniqueLiftingProperty_iff]
      intro f g _
      exact ⟨(Codiscrete.iso B X).hom, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        fun _ _ ↦ Subsingleton.elim _ _⟩
    exact {
      hasFactorization := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f, trivial, trivial⟩⟩⟩
      left_iff := fun i ↦ ⟨fun _ _ _ p _ ↦ lifts i p, fun _ ↦ trivial⟩
      right_iff := fun p ↦ ⟨fun _ _ _ i _ ↦ lifts i p, fun _ ↦ trivial⟩ }
  iso_eqToHom f := ⟨codiscreteEquiv.injective (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  wellFounded_step :=
    ⟨fun x ↦ Acc.intro x fun _ h ↦
      ((reedyStep_iff.mp h).1 (codiscreteEquiv.injective (Subsingleton.elim _ _))).elim⟩

private def equivalentToPoint {A : Type} (a : A) : Codiscrete A ≌ Point :=
  CategoryTheory.Equivalence.mk (Codiscrete.functor fun _ ↦ PUnit.unit)
    (Codiscrete.functor fun _ ↦ a)
    Codiscrete.natIso Codiscrete.natIso

example : ¬ Nonempty (ReedyCategory (Codiscrete Bool)) := by
  rw [nonempty_reedyCategory_iff_skeletal pointReedy (equivalentToPoint false)]
  intro h
  have he := h ⟨Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)⟩
  exact Bool.false_ne_true (congrArg Codiscrete.as he)

private abbrev Point' := Codiscrete (Fin 1)

private def transportedPoint : ReedyCategory Point' :=
  pointReedy.ofSkeletalEquivalence (equivalentToPoint 0)
    (fun {_ _} _ ↦ codiscreteEquiv.injective (Subsingleton.elim _ _))

example : transportedPoint.left (𝟙 (Codiscrete.mk (0 : Fin 1))) ∧
    transportedPoint.right (𝟙 (Codiscrete.mk (0 : Fin 1))) :=
  ⟨trivial, trivial⟩

end HigherToposTheory.Examples
