import HigherToposTheory.Chapter5.LocalizationAtMorphisms

/-!
Examples for HTT Warning 5.2.7.3 (`HigherToposTheory.Chapter5.LocalizationAtMorphisms`). Run with
`lake env lean -DwarningAsError=true Examples/LocalizationAtMorphisms.lean` after building the
Book.

The nerve of the poset of natural numbers becomes a point after inverting all morphisms, since
`0` is initial. The projection to the point is not a localization functor, since there is no
greatest natural number. Unlike the witness of the module, this source is filtered.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

example (f : nerve ℕ ⟶ (Δ[0] : SSet.{0})) :
    IsLocalizationAt (fun _ _ _ ↦ True) f ∧ ¬ IsLocalizationFunctor f :=
  ⟨isLocalizationAt_nerve_point (Limits.isInitialBot (α := ℕ)) f, fun h ↦ by
    obtain ⟨m, hm⟩ := h.exists_forall_le
    exact absurd (hm (m + 1)) (by omega)⟩
