module

import HigherToposTheory.Chapter1.ReedyStrictClosure
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs

/-! The thin cospan with a right leg from `x` and a left leg from `z` to `y`. -/

namespace HigherToposTheory.Examples.ReedyStrictClosure

open CategoryTheory

private inductive Cospan
  | x | y | z
  deriving DecidableEq

local instance : Fintype Cospan where
  elems := {.x, .y, .z}
  complete A := by cases A <;> simp

local instance : PartialOrder Cospan where
  le A B := A = B ∨ B = .y
  le_refl A := Or.inl rfl
  le_trans _ _ _ hAB hBC := by
    rcases hBC with rfl | hC
    · exact hAB
    · exact Or.inr hC
  le_antisymm _ _ hAB hBA := by
    rcases hAB with h | hB
    · exact h
    · rcases hBA with h | hA
      · exact h.symm
      · exact hA.trans hB.symm

private def leftMaps : MorphismProperty Cospan := fun A B _ ↦ A = B ∨ A = .z
private def rightMaps : MorphismProperty Cospan := fun A B _ ↦ A = B ∨ A = .x

private theorem left_or_right {A B : Cospan} (f : A ⟶ B) : leftMaps f ∨ rightMaps f := by
  rcases leOfHom f with h | hB
  · exact Or.inl (Or.inl h)
  · subst B
    cases A
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)

private theorem uniqueLift {A B X Y : Cospan} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : leftMaps i) (hp : rightMaps p) : HasUniqueLiftingProperty i p :=
  hasUniqueLiftingProperty_iff.mpr fun {f g} _ ↦ by
    suffices h : B ≤ X from
      ⟨homOfLE h, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        fun _ _ ↦ Subsingleton.elim _ _⟩
    rcases hi with rfl | hA
    · exact leOfHom f
    · rcases hp with rfl | hX
      · exact leOfHom g
      · subst A X
        rcases leOfHom f with h | h
        · cases h
        · cases h

private theorem eq_of_unique_self_lift {A B : Cospan} (f : A ⟶ B)
    (h : HasUniqueLiftingProperty f f) : A = B := by
  have sq : CommSq (𝟙 A) f f (𝟙 B) := ⟨by simp⟩
  obtain ⟨d, _, _⟩ := hasUniqueLiftingProperty_iff.mp h sq
  exact le_antisymm (leOfHom f) (leOfHom d)

private theorem factorizationSystem : IsOrthogonalFactorizationSystem leftMaps rightMaps where
  hasFactorization := ⟨fun f ↦ by
    rcases left_or_right f with hf | hf
    · exact ⟨{ Z := _, i := f, p := 𝟙 _, fac := Category.comp_id _, hi := hf, hp := Or.inl rfl }⟩
    · exact ⟨{ Z := _, i := 𝟙 _, p := f, fac := Category.id_comp _, hi := Or.inl rfl, hp := hf }⟩⟩
  left_iff i := by
    refine ⟨fun hi {_ _} _ hp ↦ uniqueLift hi hp, fun h ↦ ?_⟩
    rcases left_or_right i with hi | hi
    · exact hi
    · exact Or.inl (eq_of_unique_self_lift i (h i hi))
  right_iff p := by
    refine ⟨fun hp {_ _} _ hi ↦ uniqueLift hi hp, fun h ↦ ?_⟩
    rcases left_or_right p with hp | hp
    · exact Or.inl (eq_of_unique_self_lift p (h p hp))
    · exact hp

private def rank : Cospan → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

private theorem rank_lt_of_step {A B : Cospan} (h : reedyStep leftMaps rightMaps A B) :
    rank A < rank B := by
  obtain ⟨hne, ⟨f, hf⟩ | ⟨g, hg⟩⟩ := reedyStep_iff.mp h
  · have hA := hf.resolve_left hne
    have hB := (leOfHom f).resolve_left hne
    subst A B
    decide
  · have hB := hg.resolve_left (Ne.symm hne)
    have hA := (leOfHom g).resolve_left (Ne.symm hne)
    subst A B
    decide

private def reedyCospan : ReedyCategory Cospan where
  left := leftMaps
  right := rightMaps
  factorizationSystem := factorizationSystem
  iso_eqToHom f := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := Subrelation.wf (fun h ↦ rank_lt_of_step h) (measure rank).wf

private theorem step_xy : reedyStep reedyCospan.left reedyCospan.right .x .y :=
  reedyStep_iff.mpr ⟨by decide, Or.inl ⟨homOfLE (Or.inr rfl), Or.inr rfl⟩⟩

private theorem step_yz : reedyStep reedyCospan.left reedyCospan.right .y .z :=
  reedyStep_iff.mpr ⟨by decide, Or.inr ⟨homOfLE (Or.inr rfl), Or.inr rfl⟩⟩

private theorem not_step_xz : ¬ reedyStep reedyCospan.left reedyCospan.right .x .z := by
  intro h
  obtain ⟨_, ⟨f, _⟩ | ⟨g, _⟩⟩ := reedyStep_iff.mp h
  · rcases leOfHom f with h | h <;> cases h
  · rcases leOfHom g with h | h <;> cases h

/-- The original Reedy step of this three-object category fails transitivity. -/
theorem reedyCospan_step_not_transitive :
    ¬ IsTrans Cospan (reedyStep reedyCospan.left reedyCospan.right) :=
  fun h ↦ not_step_xz (h.trans _ _ _ step_xy step_yz)

/-- The closure adds the strict comparison between the two sources of the cospan. -/
example : reedyStrictClosure reedyCospan.left reedyCospan.right .x .z ∧
    ¬ reedyStep reedyCospan.left reedyCospan.right .x .z :=
  ⟨reedyStrictClosure_trans (.single step_xy) (.single step_yz), not_step_xz⟩

private theorem not_related_xz : ¬ reedyCospan.oneStepRelation .x .z := by
  rw [reedyCospan.oneStepRelation_iff]
  exact not_or_intro (by decide) not_step_xz

/-- The reflexive relation printed in HTT also fails transitivity. -/
example : ¬ IsTrans Cospan reedyCospan.oneStepRelation := by
  intro h
  exact not_related_xz (h.trans _ _ _
    (reedyCospan.oneStepRelation_iff.2 (Or.inr step_xy))
    (reedyCospan.oneStepRelation_iff.2 (Or.inr step_yz)))

/-- Only `y` can be selected as a minimum of the later two objects in the
actual order. The original left leg gives the comparison `y ≤ z`. -/
example : ∃ X ∈ ({.y, .z} : Set Cospan), X = .y ∧
    ∀ Y ∈ ({.y, .z} : Set Cospan), @LE.le Cospan reedyCospan.objectOrder.toLE Y X → Y = X := by
  let S : Set Cospan := {.y, .z}
  have hy : Cospan.y ∈ S := by simp [S]
  obtain ⟨X, hX, hmin⟩ := reedyCospan.exists_objectOrder_minimal ⟨_, hy⟩
  refine ⟨X, hX, ?_, hmin⟩
  rcases (show X = Cospan.y ∨ X = Cospan.z from by simpa [S] using hX) with h | rfl
  · exact h
  · have hrel : reedyCospan.oneStepRelation .y .z :=
      reedyCospan.oneStepRelation_iff.2 (Or.inr step_yz)
    have hEq := hmin .y hy (.single hrel)
    exact ((by decide : Cospan.y ≠ .z) hEq).elim

/-- Moving input: the same strict x-to-z comparison survives an inserted identity at y. -/
example : Relation.TransGen reedyCospan.oneStepRelation .x .z := by
  have hxy : reedyCospan.oneStepRelation .x .y :=
    reedyCospan.oneStepRelation_iff.2 (Or.inr step_xy)
  have hyz : reedyCospan.oneStepRelation .y .z :=
    reedyCospan.oneStepRelation_iff.2 (Or.inr step_yz)
  exact ((Relation.TransGen.single hxy).tail
    (reedyCospan.oneStepRelation_refl .y)).tail hyz

example : Relation.TransGen reedyCospan.oneStepRelation .x .x :=
  reedyCospan.transGen_oneStepRelation_iff.2 (Or.inl rfl)

example : ¬ reedyStrictClosure reedyCospan.left reedyCospan.right .x .x :=
  reedyStrictClosure_irrefl reedyCospan.wellFounded_step _

example : ¬ Relation.TransGen reedyCospan.oneStepRelation .z .x := by
  intro h
  rcases reedyCospan.transGen_oneStepRelation_iff.1 h with e | hzx
  · cases e
  · exact reedyStrictClosure_irrefl reedyCospan.wellFounded_step .x
      (reedyStrictClosure_trans (reedyStrictClosure_trans (.single step_xy) (.single step_yz)) hzx)

end HigherToposTheory.Examples.ReedyStrictClosure

namespace HigherToposTheory.Examples.ReedyOrderWithAutomorphisms

open CategoryTheory

/-- The one-object category of the group of order two. -/
private inductive Point
  | star

private instance : Category Point where
  Hom _ _ := Bool
  id _ := false
  comp := Bool.xor
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def automorphism : Point.star ⟶ Point.star := true

private instance : IsIso automorphism := ⟨⟨automorphism, rfl, rfl⟩⟩

private abbrev allMaps : MorphismProperty Point := ⊤
private abbrev isoMaps : MorphismProperty Point := MorphismProperty.isomorphisms Point

private theorem orthogonalClasses : IsOrthogonalFactorizationSystem allMaps isoMaps :=
  IsOrthogonalFactorizationSystem.top_isomorphisms

private theorem wellFoundedStep : WellFounded (reedyStep allMaps isoMaps) := by
  constructor
  intro a
  refine Acc.intro a fun b h ↦ ?_
  have he : b = a := by cases b; cases a; rfl
  exact ((reedyStep_iff.1 h).1 he).elim

/-- The order and its minimum exist under the printed hypotheses even though
the nonidentity automorphism precludes a Book `ReedyCategory` structure. -/
example :
    (∃ X ∈ (Set.univ : Set Point), ∀ Y ∈ (Set.univ : Set Point),
      @LE.le Point (reedyObjectOrder orthogonalClasses wellFoundedStep).toLE Y X → Y = X) ∧
    ¬ Nonempty (ReedyCategory Point) := by
  refine ⟨exists_reedyObjectOrder_minimal orthogonalClasses wellFoundedStep
    ⟨Point.star, Set.mem_univ _⟩, ?_⟩
  rintro ⟨R⟩
  obtain ⟨e, he⟩ := R.iso_eqToHom automorphism
  have h : e = rfl := Subsingleton.elim _ _
  rw [h] at he
  have hfalse : true = false := he
  cases hfalse

end HigherToposTheory.Examples.ReedyOrderWithAutomorphisms
