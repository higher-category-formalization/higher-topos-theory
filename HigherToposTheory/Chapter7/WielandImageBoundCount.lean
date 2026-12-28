module

public import Mathlib.Data.Fintype.Card

/-!
# Counting values of a restriction

A comparison that hits every element of a finite target distinguishes the
values of a restriction exactly when its image embeds into that target.
-/

public section

namespace HigherToposTheory.WielandTower.ImageBound

open Function

/-- The image of `f` has at most as many elements as `T`. -/
def Small {A B : Type} (f : A → B) (T : Type) : Prop :=
  Nonempty (Set.range f ↪ T)

/-- For a surjective composite, the image bound is equivalent to cancellation
of the comparison map on the image. -/
theorem small_iff {A B T : Type} [Finite T] (f : A → B) (g : B → T)
    (hs : Surjective (g ∘ f)) :
    Small f T ↔ ∀ a b, g (f a) = g (f b) → f a = f b := by
  let compare : Set.range f → T := fun x => g x.val
  constructor
  · rintro ⟨e⟩
    have h : Surjective compare := by
      intro t
      obtain ⟨a, ha⟩ := hs t
      exact ⟨Set.rangeFactorization f a, ha⟩
    -- The section fills the range since its composite with e fills T.
    have hr := rightInverse_surjInv h
    have hfull := Finite.surjective_of_injective (e.injective.comp hr.injective)
    have hsec : Surjective (surjInv h) := by
      intro x
      obtain ⟨t, ht⟩ := hfull (e x)
      exact ⟨t, e.injective ht⟩
    have hi := (hr.leftInverse_of_surjective hsec).injective
    intro a b hab
    exact congrArg Subtype.val (hi (a₁ := Set.rangeFactorization f a)
      (a₂ := Set.rangeFactorization f b) hab)
  · intro h
    refine ⟨⟨compare, ?_⟩⟩
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
    exact Subtype.ext (h a b hab)

end HigherToposTheory.WielandTower.ImageBound
