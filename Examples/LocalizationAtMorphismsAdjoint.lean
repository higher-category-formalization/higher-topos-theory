import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.ProductAdjunctions

/-!
Examples for the last clause of HTT Warning 5.2.7.3
(`HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint`). Run with
`lake env lean -DwarningAsError=true Examples/LocalizationAtMorphismsAdjoint.lean` after building
the Book.

Let `A` be a partially ordered set with a least element. The projection of its nerve to a point is
obtained by inverting all morphisms. It is a localization functor if and only if `A` has a greatest
element. For `A = {0 < 1 < 2}` this holds, with right adjoint the inclusion of `2`. For the natural
numbers it fails, and there is no right adjoint at all.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

private theorem isLocalizationFunctor_nerve_point_iff {A : Type} [PartialOrder A] [OrderBot A]
    (f : nerve A ⟶ (Δ[0] : SSet.{0})) : IsLocalizationFunctor f ↔ ∃ m : A, ∀ a, a ≤ m := by
  refine ⟨fun h ↦ h.exists_forall_le, fun ⟨m, hm⟩ ↦ ?_⟩
  obtain rfl : f = stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  let ht : Limits.IsTerminal m :=
    Limits.IsTerminal.ofUniqueHom (fun a ↦ homOfLE (hm a)) fun _ _ ↦ Subsingleton.elim _ _
  exact (isLocalizationAt_nerve_point (Limits.isInitialBot (α := A))
    _).isLocalizationFunctor_iff_exists_rightAdjoint.2
      ⟨_, isQuasicategoryLeftAdjoint_const_of_isFinal
        ((isFinal_nerve_iff_nonempty_isTerminal m).2 ⟨ht⟩)⟩

-- Inverting all morphisms of `{0 < 1 < 2}` gives a localization functor.
example (f : nerve (Fin 3) ⟶ (Δ[0] : SSet.{0})) :
    IsLocalizationAt (fun _ _ _ ↦ True) f ∧ IsLocalizationFunctor f :=
  ⟨isLocalizationAt_nerve_point (Limits.isInitialBot (α := Fin 3)) f,
    (isLocalizationFunctor_nerve_point_iff f).2 ⟨2, by decide⟩⟩

-- Inverting all morphisms of the natural numbers gives a functor without a right adjoint.
example (f : nerve ℕ ⟶ (Δ[0] : SSet.{0})) :
    IsLocalizationAt (fun _ _ _ ↦ True) f ∧
      ¬ ∃ g : (Δ[0] : SSet.{0}) ⟶ nerve ℕ, IsQuasicategoryLeftAdjoint f g := by
  have hf := isLocalizationAt_nerve_point (Limits.isInitialBot (α := ℕ)) f
  refine ⟨hf, fun h ↦ ?_⟩
  obtain ⟨m, hm⟩ := (isLocalizationFunctor_nerve_point_iff f).1
    (hf.isLocalizationFunctor_iff_exists_rightAdjoint.2 h)
  exact absurd (hm (m + 1)) (by omega)
