module

import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement

/-!
Subsets of `Bool`, where `∅ ⊆ {true}` is the only nonidentity weak equivalence. The diagram
on the discrete category on `Bool` has the values `{true}` at `false` and `∅` at `true`. It
is extended along the inclusion of the discrete category in the order `false < true`. The
constant diagram at `{true}` is a homotopy left Kan extension, whose values differ from the
left Kan extension of the empty replacement. Enlarging the value at `true` to the whole set
destroys the property, so the pointwise homotopy colimit test fails for some object.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.HomotopyLeftKanReplacement

namespace HigherToposTheoryExamples.HomotopyLeftKanExtension

noncomputable section

private local instance : ModelCategory (Set Bool) := modelStructure

private abbrev f : Discrete Bool ⥤ Bool := Discrete.functor id

private abbrev F : Discrete Bool ⥤ Set Bool := Discrete.functor fun b ↦ if b then ∅ else {true}

/-- The extension with value `s` at `true`. -/
private def extension (s : Set Bool) (h : {true} ⊆ s) : Bool ⥤ Set Bool :=
  Monotone.functor (f := fun b ↦ if b then s else {true}) (by
    rintro (_ | _) (_ | _) hb
    · exact le_rfl
    · exact h
    · exact absurd hb (by decide)
    · exact le_rfl)

private def α (s : Set Bool) (h : {true} ⊆ s) : F ⟶ f ⋙ extension s h :=
  Discrete.natTrans fun ⟨b⟩ ↦ homOfLE (by
    cases b
    · exact le_rfl
    · exact Set.empty_subset _)

private abbrev empty : Discrete Bool ⥤ Set Bool := (Functor.const _).obj ∅

/-- The empty diagram is a replacement of `F`. -/
private def R : ProjectiveCofibrantReplacement F where
  diagram := empty
  hom := Discrete.natTrans fun _ ↦ homOfLE (Set.empty_subset _)
  weakEquivalence := by
    rintro ⟨_ | _⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  cofibrant := by
    have : IsIso ((Functor.isInitialConst (Discrete Bool)
        (initialIsInitial (C := Set Bool))).to empty) :=
      ⟨(Functor.const _).map (homOfLE (Set.empty_subset _)), Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩
    intro X Y p _
    infer_instance

private theorem lan_empty (d : Bool) : (f.lan.obj R.diagram).obj d = ∅ :=
  Set.subset_empty_iff.1 (leOfHom ((((f.lanAdjunction (Set Bool)).homEquiv empty
    ((Functor.const _).obj ∅)).symm (𝟙 _)).app d))

private theorem isHomotopyLeftKanExtension_iff_value (s : Set Bool) (h : {true} ⊆ s) :
    IsHomotopyLeftKanExtension (α s h) ↔ s = {true} := by
  obtain ⟨_, I, P, _, _, hI, hP⟩ := modelStructure_isCombinatorial
  rw [isHomotopyLeftKanExtension_iff_of_projectiveReplacement hI hP (α s h) R]
  constructor
  · intro hw
    obtain hs | hs := hw true
    · have hs : ∅ = s := (lan_empty true).symm.trans hs
      exact absurd (hs ▸ h : ({true} : Set Bool) ⊆ ∅) (by simp)
    · exact hs.2
  · rintro rfl (_ | _)
    · exact .inr ⟨lan_empty false, rfl⟩
    · exact .inr ⟨lan_empty true, rfl⟩

example : IsHomotopyLeftKanExtension (α {true} le_rfl) ∧
    ¬ IsHomotopyLeftKanExtension (α Set.univ (Set.subset_univ _)) ∧
    IsHomotopyColimit ((Functor.LeftExtension.mk _ (α {true} le_rfl)).coconeAt true) ∧
    ¬ ∀ d, IsHomotopyColimit
      ((Functor.LeftExtension.mk _ (α Set.univ (Set.subset_univ _))).coconeAt d) := by
  obtain ⟨_, I, P, _, _, hI, hP⟩ := modelStructure_isCombinatorial
  have h₀ := (isHomotopyLeftKanExtension_iff_value {true} le_rfl).2 rfl
  have h₁ : ¬ IsHomotopyLeftKanExtension (α Set.univ (Set.subset_univ _)) := fun h ↦ by
    have hs := (isHomotopyLeftKanExtension_iff_value _ _).1 h
    exact Bool.false_ne_true (hs.le (Set.mem_univ false))
  exact ⟨h₀, h₁, (isHomotopyLeftKanExtension_iff hI hP _).1 h₀ true,
    fun h ↦ h₁ ((isHomotopyLeftKanExtension_iff hI hP _).2 h)⟩

end

end HigherToposTheoryExamples.HomotopyLeftKanExtension
