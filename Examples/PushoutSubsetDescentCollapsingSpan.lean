module

import HigherToposTheory.Chapter6.PushoutSubsetDescent

open CategoryTheory CategoryTheory.Limits HigherToposTheory

namespace B45Regression

private def f : Bool ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
private def g : Bool ⟶ Bool := 𝟙 Bool

private def shared : PushoutCompatibleSubsets f g :=
  ⟨({false}, Set.univ), by
    ext b
    simp [f, g]⟩

private def unshared : PushoutCompatibleSubsets f g :=
  ⟨({true}, ∅), by
    ext b
    simp [f, g]⟩

/-- The original right leg of this pushout identifies its two Boolean points.
Compatible subsets must include or exclude both identified points together,
while the unglued left point may be treated independently. -/
private theorem collapsingPushoutDescent :
    pushout.inr f g false = pushout.inr f g true ∧
    ∃ S T : Set (pushout f g),
      pushout.inl f g false ∈ S ∧ pushout.inl f g true ∉ S ∧
      (∀ b, pushout.inr f g b ∈ S) ∧
      pushout.inl f g true ∈ T ∧ pushout.inl f g false ∉ T ∧
      (∀ b, pushout.inr f g b ∉ T) ∧ S ≠ T := by
  have hfalse := congrArg (fun k : Bool ⟶ pushout f g ↦ k false) (pushout.condition (f := f) (g := g))
  have htrue := congrArg (fun k : Bool ⟶ pushout f g ↦ k true) (pushout.condition (f := f) (g := g))
  change pushout.inl f g false = pushout.inr f g false at hfalse
  change pushout.inl f g false = pushout.inr f g true at htrue
  refine ⟨hfalse.symm.trans htrue, ?_⟩
  let h : IsPushout f g (pushout.inl f g) (pushout.inr f g) :=
    IsPushout.of_hasPushout f g
  let S := (pushoutSubsetsOrderIso h).symm shared
  let T := (pushoutSubsetsOrderIso h).symm unshared
  have hSL : pushout.inl f g ⁻¹' S = {false} :=
    preimage_pushoutSubsetsOrderIso_symm_inl h shared
  have hSR : pushout.inr f g ⁻¹' S = Set.univ :=
    preimage_pushoutSubsetsOrderIso_symm_inr h shared
  have hTL : pushout.inl f g ⁻¹' T = {true} :=
    preimage_pushoutSubsetsOrderIso_symm_inl h unshared
  have hTR : pushout.inr f g ⁻¹' T = ∅ :=
    preimage_pushoutSubsetsOrderIso_symm_inr h unshared
  have hs : pushout.inl f g false ∈ S := by
    change false ∈ pushout.inl f g ⁻¹' S
    rw [hSL]
    simp
  have ht : pushout.inl f g false ∉ T := by
    change false ∉ pushout.inl f g ⁻¹' T
    rw [hTL]
    simp
  refine ⟨S, T, hs, ?_, ?_, ?_, ht, ?_, ?_⟩
  · change true ∉ pushout.inl f g ⁻¹' S
    rw [hSL]
    simp
  · intro b
    change b ∈ pushout.inr f g ⁻¹' S
    rw [hSR]
    simp
  · change true ∈ pushout.inl f g ⁻¹' T
    rw [hTL]
    simp
  · intro b
    change b ∉ pushout.inr f g ⁻¹' T
    rw [hTR]
    simp
  · intro he
    exact ht (he ▸ hs)

end B45Regression
