module

import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Order.BooleanAlgebra.Set

/-! A pushout in the four-element Boolean lattice in which both weak equivalences are
nonisomorphisms. Use the model structure with all maps weak equivalences and cofibrations,
and only isomorphisms as fibrations. -/

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheoryExamples

private abbrev Square := Set Bool

local instance : ModelCategory Square := by
  letI : CategoryWithCofibrations Square := ⟨⊤⟩
  letI : CategoryWithFibrations Square := ⟨MorphismProperty.isomorphisms Square⟩
  letI : CategoryWithWeakEquivalences Square := ⟨⊤⟩
  have factor : MorphismProperty.HasFactorization (⊤ : MorphismProperty Square)
      (MorphismProperty.isomorphisms Square) :=
    ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := trivial
      hp := by change IsIso (𝟙 Y); infer_instance }⟩⟩
  exact {
    cm2 := by
      change (⊤ : MorphismProperty Square).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := by
      change (MorphismProperty.isomorphisms Square).IsStableUnderRetracts
      infer_instance
    cm3c := ⟨by intros; trivial⟩
    cm4a _ p _ _ hp := by
      have : IsIso p := hp.mem
      infer_instance
    cm4b _ p _ hp _ := by
      have : IsIso p := hp.mem
      infer_instance
    cm5a := by
      change MorphismProperty.HasFactorization ((⊤ : MorphismProperty Square) ⊓ ⊤)
        (MorphismProperty.isomorphisms Square)
      simpa only [inf_top_eq] using factor
    cm5b := by
      change MorphismProperty.HasFactorization ⊤ (MorphismProperty.isomorphisms Square ⊓ ⊤)
      simpa only [inf_top_eq] using factor }

private abbrev a : Square := ∅
private abbrev b : Square := {false}
private abbrev a' : Square := {true}
private abbrev b' : Square := Set.univ

private def i : a ⟶ b := homOfLE (Set.empty_subset b)
private def j : a ⟶ a' := homOfLE (Set.empty_subset a')
private def j' : b ⟶ b' := homOfLE (Set.subset_univ b)
private def i' : a' ⟶ b' := homOfLE (Set.subset_univ a')

private theorem isPushout_of_corners : IsPushout i j j' i' := by
  have hUnion : b ⊔ a' = b' := by
    ext x
    cases x <;> simp [b, a', b']
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (Subsingleton.elim _ _)
    (fun s ↦ homOfLE ?_) (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _))
  rw [← hUnion]
  exact sup_le (leOfHom s.inl) (leOfHom s.inr)

example : WeakEquivalence j' := by
  have h := HigherToposTheory.isLeftProper_of_all_cofibrant Square (fun _ ↦ ⟨trivial⟩)
  exact (HigherToposTheory.isLeftProper_iff Square).1 h isPushout_of_corners ⟨trivial⟩ ⟨trivial⟩

example : WeakEquivalence j' ∧ ¬ IsIso j ∧ ¬ IsIso j' := by
  have : IsCofibrant a := ⟨trivial⟩
  have : IsCofibrant a' := ⟨trivial⟩
  have : Cofibration i := ⟨trivial⟩
  have : WeakEquivalence j := ⟨trivial⟩
  refine ⟨HigherToposTheory.weakEquivalence_of_isPushout_of_cofibrant isPushout_of_corners, ?_, ?_⟩
  · intro h
    have he := (PartialOrder.isIso_iff_eq j).mp h
    have : true ∈ a := he ▸ (by simp [a'] : true ∈ a')
    simp [a] at this
  · intro h
    have he := (PartialOrder.isIso_iff_eq j').mp h
    have : true ∈ b := he ▸ (by simp [b'] : true ∈ b')
    simp [b] at this

end HigherToposTheoryExamples
