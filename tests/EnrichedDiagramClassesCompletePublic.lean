module

import HigherToposTheory

/-! Public root import regression test for HTT Definition A.3.3.1
(`HigherToposTheory.Chapter1.EnrichedDiagramClassesComplete`). -/

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory (EnrichedTensors EnrichedCotensors EnrichedFunctorCategory IsQuillenAdjunction)
open HigherToposTheory.EnrichedFunctorCategory

universe u v w a h

example {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
    [EnrichedOrdinaryCategory V A] [ModelCategory A]
    {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    (injectiveCofibrations α ↔ ∀ x : C, Cofibration (component α x)) ∧
    (projectiveFibrations α ↔ ∀ x : C, Fibration (component α x)) ∧
    (diagramWeakEquivalences α ↔ ∀ x : C, WeakEquivalence (component α x)) ∧
    (injectiveFibrations α ↔ ∀ ⦃X Y : EnrichedFunctorCategory V C A⦄ (β : X ⟶ Y),
      injectiveCofibrations β → diagramWeakEquivalences β → HasLiftingProperty β α) ∧
    (projectiveCofibrations α ↔ ∀ ⦃X Y : EnrichedFunctorCategory V C A⦄ (β : X ⟶ Y),
      projectiveFibrations β → diagramWeakEquivalences β → HasLiftingProperty α β) :=
  ⟨injectiveCofibrations_iff α,
   projectiveFibrations_iff α,
   diagramWeakEquivalences_iff α,
   injectiveFibrations_iff α,
   projectiveCofibrations_iff α⟩

example {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
    [EnrichedOrdinaryCategory V A] [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations ∧
    injectiveFibrations (V := V) (C := C) (A := A) ≤ projectiveFibrations ∧
    Nonempty (ModelCategory (EnrichedFunctorCategory V C A)) := by
  obtain ⟨P, _, _, _, hCof, _, hFib, _, _⟩ :=
    exists_enrichedDiagramModelStructures_classes (C := C) T S hV hT I J hI hJ
  exact ⟨hCof, hFib, ⟨P⟩⟩

example {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
    {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
    {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
    [ModelCategory A] [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ (Pc : ModelCategory (EnrichedFunctorCategory V C A))
      (Pd : ModelCategory (EnrichedFunctorCategory V D A)),
      letI := Pc
      letI := Pd
      cofibrations (EnrichedFunctorCategory V C A) = projectiveCofibrations ∧
      cofibrations (EnrichedFunctorCategory V D A) = projectiveCofibrations ∧
      IsQuillenAdjunction (extensionLeftAdjunction T S f) := by
  obtain ⟨⟨Pc, Pd, hcC, hcD, _, _, _, _, hq⟩, _⟩ :=
    exists_enrichedDiagramRestrictionQuillen_classes T S f hV hT I J hI hJ
  exact ⟨Pc, Pd, hcC, hcD, hq⟩

example : List Lean.Name := [
  ``injectiveCofibrations,
  ``injectiveCofibrations_iff,
  ``projectiveFibrations,
  ``projectiveFibrations_iff,
  ``diagramWeakEquivalences,
  ``diagramWeakEquivalences_iff,
  ``injectiveFibrations,
  ``injectiveFibrations_iff,
  ``projectiveCofibrations,
  ``projectiveCofibrations_iff,
  ``injectiveTrivialCofibrations_eq,
  ``injectiveTrivialCofibrations_iff,
  ``projectiveTrivialFibrations_eq,
  ``projectiveTrivialFibrations_iff,
  ``projectiveCofibrations_le_injectiveCofibrations,
  ``projectiveTrivialCofibrations_le_injectiveTrivialCofibrations,
  ``injectiveTrivialFibrations_le_projectiveTrivialFibrations,
  ``projectiveModel_classes_eq,
  ``injectiveModel_classes_eq,
  ``exists_enrichedDiagramModelStructures_classes,
  ``exists_enrichedDiagramRestrictionQuillen_classes]
