module

import HigherToposTheory.Chapter5.IndIdempotentCompletionEquivalence

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.IndIdempotentCompletionEquivalence`
(HTT Lemma 5.5.1.3).
-/

open CategoryTheory SSet HigherToposTheory

universe u v

example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentComplete (indObjects C κ : SSet.{u + 1}) :=
  isIdempotentComplete_indObjects C hκ

example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {E : SSet.{u + 1}} (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ)
    (g : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ E) :
    ∃ G : (indObjects C κ : SSet.{u + 1}) ⟶ E,
      IsSmallKappaContinuous.{u + 1, v, u} G κ ∧
      AreHomotopic (indYonedaEmbedding C κ hκ ≫ G) g :=
  exists_isSmallKappaContinuous_of_indYoneda C hκ hE g

example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {E : SSet.{u + 1}} (hE : HasSmallKappaFilteredColimits.{u + 1, v, u} E κ)
    {G₁ G₂ : (indObjects C κ : SSet.{u + 1}) ⟶ E}
    (hG₁ : IsSmallKappaContinuous.{u + 1, v, u} G₁ κ)
    (hG₂ : IsSmallKappaContinuous.{u + 1, v, u} G₂ κ)
    (h : AreHomotopic (indYonedaEmbedding C κ hκ ≫ G₁) (indYonedaEmbedding C κ hκ ≫ G₂)) :
    AreHomotopic G₁ G₂ :=
  areHomotopic_of_isSmallKappaContinuous_indYoneda C hκ hE hG₁ hG₂ h

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    ∃ F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, v, u} F κ ∧
      AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
        ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ) :=
  exists_indMap f κ hκ

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    IsSmallKappaContinuous.{u + 1, v, u} (indMap f κ hκ) κ ∧
      AreHomotopic (indYonedaEmbedding C κ hκ ≫ indMap f κ hκ)
        ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ) :=
  ⟨indMap_isSmallKappaContinuous f κ hκ, indMap_comp_indYoneda f κ hκ⟩

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ (indObjects D κ : SSet.{u + 1})}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hcomm : AreHomotopic (indYonedaEmbedding C κ hκ ≫ F)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ indYonedaEmbedding D κ hκ)) :
    SSet.categoricalEquivalences F ∧ SimplicialMap.IsCategoricalEquivalence F :=
  ⟨categoricalEquivalences_of_isIdempotentCompletion hf hκ hF hcomm,
    isCategoricalEquivalence_of_isIdempotentCompletion hf hκ hF hcomm⟩

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f)
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    SSet.categoricalEquivalences (indMap f κ hκ) ∧
      SimplicialMap.IsCategoricalEquivalence (indMap f κ hκ) :=
  ⟨categoricalEquivalences_indMap_of_isIdempotentCompletion hf κ hκ,
    isCategoricalEquivalence_indMap_of_isIdempotentCompletion hf κ hκ⟩
