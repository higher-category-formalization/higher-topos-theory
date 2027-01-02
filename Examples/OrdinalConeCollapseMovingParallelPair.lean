module

import HigherToposTheory.Chapter2.OrdinalConeCollapse
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
A moving regression for the actual cone-collapse producer. Glue the final
vertex of `Fin 2` to the source of the walking parallel pair. Collapsing the
`Fin 2` block recovers the walking parallel pair, with the distinct labelled
arrows lifted to Homs whose source is the other vertex of the old block.
-/

open CategoryTheory CategoryTheory.Limits

namespace A68OrdinalConeCollapse

noncomputable section

private abbrev A : Cat.{0, 0} := Cat.of (Fin 1)
private abbrev B : Cat.{0, 0} := Cat.of WalkingParallelPair
private abbrev E : Cat.{0, 0} := Cat.of (Fin 2)

local instance : Subsingleton A := inferInstanceAs (Subsingleton (Fin 1))

private def i : A ⟶ B :=
  ((Functor.const (Fin 1)).obj WalkingParallelPair.zero).toCatHom
private def j : A ⟶ E :=
  ((Functor.const (Fin 1)).obj (1 : Fin 2)).toCatHom
private def k : E ⟶ A :=
  ((Functor.const (Fin 2)).obj (0 : Fin 1)).toCatHom

private theorem j_k : j ≫ k = 𝟙 A := by
  apply Cat.ext
  have h : ∀ X : A, (j ≫ k).toFunctor.obj X = (𝟙 A : A ⟶ A).toFunctor.obj X := by
    intro X
    change (0 : Fin 1) = X
    exact Subsingleton.elim _ _
  exact CategoryTheory.Functor.ext h (fun _ _ _ ↦ by
    change (_ : (0 : Fin 1) ⟶ 0) = _
    exact Subsingleton.elim _ _)

private abbrev P := pushout i j
private abbrev b : B ⟶ P := pushout.inl i j
private abbrev e : E ⟶ P := pushout.inr i j
private theorem hP : IsPushout i j b e := IsPushout.of_hasPushout i j

private theorem square : i ≫ 𝟙 B = j ≫ (k ≫ i) := by
  rw [Category.comp_id, ← Category.assoc, j_k, Category.id_comp]

private def q : P ⟶ B := hP.desc (𝟙 B) (k ≫ i) square
private theorem qB : b ≫ q = 𝟙 B := hP.inl_desc _ _ square
private theorem qE : e ≫ q = k ≫ i := hP.inr_desc _ _ square

private theorem hQ : IsPushout i (j ≫ k) (𝟙 B) i := by
  rw [j_k]
  exact IsPushout.of_id_snd

private theorem iFull : i.toFunctor.Full where
  map_surjective {X Y} f := by
    have h : X = Y := by
      exact Subsingleton.elim _ _
    subst Y
    refine ⟨𝟙 X, ?_⟩
    change WalkingParallelPairHom.id WalkingParallelPair.zero = f
    cases f
    rfl

private theorem iClosed {x y : B} (f : x ⟶ y)
    (hy : y ∈ Set.range i.toFunctor.obj) : x ∈ Set.range i.toFunctor.obj := by
  obtain ⟨z, rfl⟩ := hy
  change x ⟶ WalkingParallelPair.zero at f
  cases f
  exact ⟨(0 : Fin 1), rfl⟩

private theorem one_not_old : (WalkingParallelPair.one : B) ∉ Set.range i.toFunctor.obj := by
  rintro ⟨z, hz⟩
  change WalkingParallelPair.zero = WalkingParallelPair.one at hz
  cases hz

private def initialE : IsInitial (show E from (0 : Fin 2)) := by
  change IsInitial (0 : Fin 2)
  exact IsInitial.ofUniqueHom (fun y ↦ homOfLE (Fin.zero_le y))
    (fun _ _ ↦ Subsingleton.elim _ _)

private abbrev source : P := e.toFunctor.obj (show E from (0 : Fin 2))
private abbrev target : P := b.toFunctor.obj WalkingParallelPair.one

private theorem source_eq : q.toFunctor.obj source = (WalkingParallelPair.zero : B) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor qE) (show E from (0 : Fin 2))
private theorem target_eq : q.toFunctor.obj target = (WalkingParallelPair.one : B) :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor qB) (WalkingParallelPair.one : B)

private def moved (a : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) :
    q.toFunctor.obj source ⟶ q.toFunctor.obj target :=
  eqToHom source_eq ≫ a ≫ eqToHom target_eq.symm

example : ∃ f g : source ⟶ target, f ≠ g ∧
    q.toFunctor.map f = moved WalkingParallelPairHom.left ∧
    q.toFunctor.map g = moved WalkingParallelPairHom.right := by
  have h : Function.Bijective (q.toFunctor.map (X := source) (Y := target)) :=
    HigherToposTheory.OrdinalConeCollapse.initialCollapseBijective hP hQ qB qE (show A from (0 : Fin 1)) rfl
      (fun x y _ ↦ by
        exact Subsingleton.elim _ _) iFull iClosed initialE
      WalkingParallelPair.one one_not_old
  obtain ⟨f, hf⟩ := h.2 (moved WalkingParallelPairHom.left)
  obtain ⟨g, hg⟩ := h.2 (moved WalkingParallelPairHom.right)
  refine ⟨f, g, ?_, hf, hg⟩
  intro he
  have hw : moved WalkingParallelPairHom.left = moved WalkingParallelPairHom.right :=
    hf.symm.trans ((congrArg q.toFunctor.map he).trans hg)
  change eqToHom source_eq ≫ WalkingParallelPairHom.left ≫ eqToHom target_eq.symm =
    eqToHom source_eq ≫ WalkingParallelPairHom.right ≫ eqToHom target_eq.symm at hw
  have hl := (cancel_mono (eqToHom target_eq.symm)).mp ((cancel_epi (eqToHom source_eq)).mp hw)
  cases hl

end

end A68OrdinalConeCollapse
