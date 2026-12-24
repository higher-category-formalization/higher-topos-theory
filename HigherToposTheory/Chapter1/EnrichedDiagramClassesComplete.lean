module

public import HigherToposTheory.Chapter1.EnrichedDiagramCofibrationGeneration
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter1.IdentityQuillenEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Projective and injective morphism classes on enriched diagrams

[HTT Definition A.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=888),
April 2017, printed p. 870.

This module completes the API for the five morphism classes on an enriched functor
category `A^C = EnrichedFunctorCategory V C A`:

1. Injective cofibrations (`injectiveCofibrations`): componentwise cofibrations.
2. Projective fibrations (`projectiveFibrations`): componentwise fibrations.
3. Weak equivalences (`diagramWeakEquivalences`): componentwise weak equivalences.
4. Injective fibrations (`injectiveFibrations`): right lifting property against
   morphisms that are simultaneously weak equivalences and injective cofibrations.
5. Projective cofibrations (`projectiveCofibrations`): left lifting property against
   morphisms that are simultaneously weak equivalences and projective fibrations.

It provides the exact membership equivalences, closure properties (retracts,
composition, pushouts, pullbacks, and 2-out-of-3), the fundamental inclusions
between the projective and injective classes, and exact compatibility with the
model structures of HTT Proposition A.3.3.2 (`exists_enrichedDiagramModelStructures`)
and the Quillen restriction adjunctions of HTT Proposition A.3.3.7
(`exists_enrichedDiagramRestrictionQuillen`).
-/

public section

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

universe u v w a h

namespace HigherToposTheory.EnrichedFunctorCategory

section BasicCharacterizations

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

instance componentwise_containsIdentities (P : MorphismProperty A) [P.ContainsIdentities] :
    (componentwise (V := V) (C := C) P).ContainsIdentities where
  id_mem F x := by simpa only [component_id] using P.id_mem (F.toEnrichedFunctor.obj x)

instance componentwise_isMultiplicative (P : MorphismProperty A) [P.IsMultiplicative] :
    (componentwise (V := V) (C := C) P).IsMultiplicative where
  comp_mem f g hf hg x := by
    simpa only [component_comp] using P.comp_mem _ _ (hf x) (hg x)

instance componentwise_respectsIso (P : MorphismProperty A) [P.RespectsIso] :
    (componentwise (V := V) (C := C) P).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e hf x ↦
    (P.arrow_mk_iso_iff ((evaluation x).mapArrow.mapIso e)).1 (hf x)

/-- If every evaluation preserves pushouts, any target class stable under cobase change
yields a componentwise class stable under cobase change. -/
theorem componentwise_isStableUnderCobaseChange (P : MorphismProperty A)
    [P.IsStableUnderCobaseChange]
    [∀ x : C, PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (C := C) (A := A) x)] :
    (componentwise (V := V) (C := C) P).IsStableUnderCobaseChange where
  of_isPushout sq hf x := P.of_isPushout (sq.map (evaluation x)) (hf x)

/-- With enriched cotensors and pushouts in the target, any target class stable under
cobase change yields a componentwise class stable under cobase change. -/
theorem componentwise_isStableUnderCobaseChange_of_cotensors (S : EnrichedCotensors V A)
    [HasPushouts A] (P : MorphismProperty A) [P.IsStableUnderCobaseChange] :
    (componentwise (V := V) (C := C) P).IsStableUnderCobaseChange := by
  let (X : A) : ((eHomFunctor V A).flip.obj X).IsRightAdjoint :=
    (S.cotensorParameterAdjunction X).isRightAdjoint
  let (x : C) : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (C := C) (A := A) x) :=
    evaluation_preservesColimitsOfShape x
  exact componentwise_isStableUnderCobaseChange P

/-- If every evaluation preserves pullbacks, any target class stable under base change
yields a componentwise class stable under base change. -/
theorem componentwise_isStableUnderBaseChange (P : MorphismProperty A)
    [P.IsStableUnderBaseChange]
    [∀ x : C, PreservesLimitsOfShape WalkingCospan (evaluation (V := V) (C := C) (A := A) x)] :
    (componentwise (V := V) (C := C) P).IsStableUnderBaseChange where
  of_isPullback sq hf x := P.of_isPullback (sq.map (evaluation x)) (hf x)

/-- With enriched tensors and pullbacks in the target, any target class stable under
base change yields a componentwise class stable under base change. -/
theorem componentwise_isStableUnderBaseChange_of_tensors (T : EnrichedTensors V A)
    [HasPullbacks A] (P : MorphismProperty A) [P.IsStableUnderBaseChange] :
    (componentwise (V := V) (C := C) P).IsStableUnderBaseChange := by
  let (X : A) : (eCoyoneda V X).IsRightAdjoint := (T.tensorParameterAdjunction X).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape WalkingCospan V A := ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
  let (x : C) : PreservesLimitsOfShape WalkingCospan (evaluation (V := V) (C := C) (A := A) x) :=
    evaluation_preservesLimitsOfShape x
  exact componentwise_isStableUnderBaseChange P

section DefinitionA331

variable [ModelCategory A]

/-- **HTT Definition A.3.3.1 (1)**: a natural transformation in `A^C` is an injective
cofibration iff each component `F(C) ⟶ G(C)` is a cofibration in `A`. -/
theorem injectiveCofibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    injectiveCofibrations (V := V) (C := C) (A := A) α ↔
      ∀ x : C, Cofibration (component α x) := by
  simp only [injectiveCofibrations, componentwise, cofibration_iff]

/-- **HTT Definition A.3.3.1 (2)**: a natural transformation in `A^C` is a projective
fibration iff each component `F(C) ⟶ G(C)` is a fibration in `A`. -/
theorem projectiveFibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    projectiveFibrations (V := V) (C := C) (A := A) α ↔
      ∀ x : C, Fibration (component α x) := by
  simp only [projectiveFibrations, componentwise, fibration_iff]

/-- **HTT Definition A.3.3.1 (3)**: a natural transformation in `A^C` is a weak
equivalence iff each component `F(C) ⟶ G(C)` is a weak equivalence in `A`. -/
theorem diagramWeakEquivalences_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    diagramWeakEquivalences (V := V) (C := C) (A := A) α ↔
      ∀ x : C, WeakEquivalence (component α x) := by
  simp only [diagramWeakEquivalences, componentwise, weakEquivalence_iff]

/-- **HTT Definition A.3.3.1 (4)**: a natural transformation in `A^C` is an injective
fibration iff it has the right lifting property against every morphism in `A^C` that
is simultaneously a weak equivalence and an injective cofibration. -/
theorem injectiveFibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    injectiveFibrations (V := V) (C := C) (A := A) α ↔
      ∀ ⦃X Y : EnrichedFunctorCategory V C A⦄ (β : X ⟶ Y),
        injectiveCofibrations β → diagramWeakEquivalences β → HasLiftingProperty β α :=
  ⟨fun h _ _ β hβ hw ↦ h β ⟨hβ, hw⟩, fun h _ _ β hβ ↦ h β hβ.1 hβ.2⟩

/-- **HTT Definition A.3.3.1 (5)**: a natural transformation in `A^C` is a projective
cofibration iff it has the left lifting property against every morphism in `A^C` that
is simultaneously a weak equivalence and a projective fibration. -/
theorem projectiveCofibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    projectiveCofibrations (V := V) (C := C) (A := A) α ↔
      ∀ ⦃X Y : EnrichedFunctorCategory V C A⦄ (β : X ⟶ Y),
        projectiveFibrations β → diagramWeakEquivalences β → HasLiftingProperty α β :=
  ⟨fun h _ _ β hβ hw ↦ h β ⟨hβ, hw⟩, fun h _ _ β hβ ↦ h β hβ.1 hβ.2⟩

/-- Injective trivial cofibrations are the componentwise trivial cofibrations. -/
theorem injectiveTrivialCofibrations_eq :
    injectiveCofibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences =
      componentwise (trivialCofibrations A) :=
  (componentwise_inf (cofibrations A) (weakEquivalences A)).symm

/-- Membership in the injective trivial cofibrations is tested componentwise. -/
theorem injectiveTrivialCofibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    (injectiveCofibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences) α ↔
      ∀ x : C, Cofibration (component α x) ∧ WeakEquivalence (component α x) := by
  rw [injectiveTrivialCofibrations_eq]
  simp only [componentwise, mem_trivialCofibrations_iff]

/-- Projective trivial fibrations are the componentwise trivial fibrations. -/
theorem projectiveTrivialFibrations_eq :
    projectiveFibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences =
      componentwise (trivialFibrations A) :=
  (componentwise_inf (fibrations A) (weakEquivalences A)).symm

/-- Membership in the projective trivial fibrations is tested componentwise. -/
theorem projectiveTrivialFibrations_iff {F G : EnrichedFunctorCategory V C A} (α : F ⟶ G) :
    (projectiveFibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences) α ↔
      ∀ x : C, Fibration (component α x) ∧ WeakEquivalence (component α x) := by
  rw [projectiveTrivialFibrations_eq]
  simp only [componentwise, mem_trivialFibrations_iff]

/-- Injective fibrations are the right lifting class of componentwise trivial cofibrations. -/
theorem injectiveFibrations_eq_rlp_componentwise :
    injectiveFibrations (V := V) (C := C) (A := A) =
      (componentwise (trivialCofibrations A)).rlp := by
  rw [injectiveFibrations, injectiveTrivialCofibrations_eq]

/-- Projective cofibrations are the left lifting class of componentwise trivial fibrations. -/
theorem projectiveCofibrations_eq_llp_componentwise :
    projectiveCofibrations (V := V) (C := C) (A := A) =
      (componentwise (trivialFibrations A)).llp := by
  rw [projectiveCofibrations, projectiveTrivialFibrations_eq]

/-! ### Closure properties of the five Definition A.3.3.1 classes -/

/-- Diagram weak equivalences satisfy the 2-out-of-3 property. -/
theorem diagramWeakEquivalences_hasTwoOutOfThreeProperty :
    (diagramWeakEquivalences (V := V) (C := C) (A := A)).HasTwoOutOfThreeProperty :=
  inferInstance

/-- Diagram weak equivalences are stable under retracts. -/
theorem diagramWeakEquivalences_isStableUnderRetracts :
    (diagramWeakEquivalences (V := V) (C := C) (A := A)).IsStableUnderRetracts :=
  inferInstance

/-- Projective cofibrations are stable under retracts. -/
theorem projectiveCofibrations_isStableUnderRetracts :
    (projectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderRetracts := by
  unfold projectiveCofibrations
  infer_instance

/-- Projective cofibrations are stable under cobase change (pushouts). -/
theorem projectiveCofibrations_isStableUnderCobaseChange :
    (projectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderCobaseChange := by
  unfold projectiveCofibrations
  infer_instance

/-- Projective cofibrations are closed under identities and composition. -/
theorem projectiveCofibrations_isMultiplicative :
    (projectiveCofibrations (V := V) (C := C) (A := A)).IsMultiplicative := by
  unfold projectiveCofibrations
  infer_instance

/-- Injective fibrations are stable under retracts. -/
theorem injectiveFibrations_isStableUnderRetracts :
    (injectiveFibrations (V := V) (C := C) (A := A)).IsStableUnderRetracts := by
  unfold injectiveFibrations
  infer_instance

/-- Injective fibrations are stable under base change (pullbacks). -/
theorem injectiveFibrations_isStableUnderBaseChange :
    (injectiveFibrations (V := V) (C := C) (A := A)).IsStableUnderBaseChange := by
  unfold injectiveFibrations
  infer_instance

/-- Injective fibrations are closed under identities and composition. -/
theorem injectiveFibrations_isMultiplicative :
    (injectiveFibrations (V := V) (C := C) (A := A)).IsMultiplicative := by
  unfold injectiveFibrations
  infer_instance

/-- Injective cofibrations are stable under retracts. -/
theorem injectiveCofibrations_isStableUnderRetracts :
    (injectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderRetracts :=
  inferInstance

/-- Injective cofibrations are stable under cobase change (pushouts) when `A` has
enriched cotensors and pushouts. -/
theorem injectiveCofibrations_isStableUnderCobaseChange (S : EnrichedCotensors V A)
    [HasPushouts A] :
    (injectiveCofibrations (V := V) (C := C) (A := A)).IsStableUnderCobaseChange := by
  have : (cofibrations A).IsStableUnderCobaseChange := by
    rw [← trivialFibrations_llp]
    infer_instance
  exact componentwise_isStableUnderCobaseChange_of_cotensors S (cofibrations A)

/-- Injective trivial cofibrations are stable under cobase change (pushouts) when `A` has
enriched cotensors and pushouts. -/
theorem injectiveTrivialCofibrations_isStableUnderCobaseChange (S : EnrichedCotensors V A)
    [HasPushouts A] :
    (injectiveCofibrations (V := V) (C := C) (A := A) ⊓
      diagramWeakEquivalences).IsStableUnderCobaseChange := by
  rw [injectiveTrivialCofibrations_eq]
  have : (trivialCofibrations A).IsStableUnderCobaseChange := by
    rw [← fibrations_llp]
    infer_instance
  exact componentwise_isStableUnderCobaseChange_of_cotensors S (trivialCofibrations A)

/-- Projective fibrations are stable under retracts. -/
theorem projectiveFibrations_isStableUnderRetracts :
    (projectiveFibrations (V := V) (C := C) (A := A)).IsStableUnderRetracts :=
  inferInstance

/-- Projective fibrations are stable under base change (pullbacks) when `A` has
enriched tensors and pullbacks. -/
theorem projectiveFibrations_isStableUnderBaseChange (T : EnrichedTensors V A)
    [HasPullbacks A] :
    (projectiveFibrations (V := V) (C := C) (A := A)).IsStableUnderBaseChange := by
  have : (fibrations A).IsStableUnderBaseChange := by
    rw [← trivialCofibrations_rlp]
    infer_instance
  exact componentwise_isStableUnderBaseChange_of_tensors T (fibrations A)

/-- Projective trivial fibrations are stable under base change (pullbacks) when `A` has
enriched tensors and pullbacks. -/
theorem projectiveTrivialFibrations_isStableUnderBaseChange (T : EnrichedTensors V A)
    [HasPullbacks A] :
    (projectiveFibrations (V := V) (C := C) (A := A) ⊓
      diagramWeakEquivalences).IsStableUnderBaseChange := by
  rw [projectiveTrivialFibrations_eq]
  have : (trivialFibrations A).IsStableUnderBaseChange := by
    rw [← cofibrations_rlp]
    infer_instance
  exact componentwise_isStableUnderBaseChange_of_tensors T (trivialFibrations A)

end DefinitionA331

end BasicCharacterizations

section ModelComparison

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A] [ModelCategory A]

local notation "D" => EnrichedFunctorCategory V C A

/-- In any model structure on `A^C` whose fibrations are the projective fibrations and
whose weak equivalences are the componentwise weak equivalences, the cofibrations are
automatically the projective cofibrations of HTT Definition A.3.3.1. -/
theorem cofibrations_eq_projectiveCofibrations_of_fibrations_weakEquivalences
    (P : ModelCategory D)
    (hF : letI := P; fibrations D = projectiveFibrations)
    (hW : letI := P; weakEquivalences D = diagramWeakEquivalences) :
    (letI := P; cofibrations D = projectiveCofibrations) := by
  let := P
  rw [← trivialFibrations_llp, trivialFibrations, hF, hW, projectiveCofibrations]

/-- In any model structure on `A^C` whose cofibrations are the injective cofibrations and
whose weak equivalences are the componentwise weak equivalences, the fibrations are
automatically the injective fibrations of HTT Definition A.3.3.1. -/
theorem fibrations_eq_injectiveFibrations_of_cofibrations_weakEquivalences
    (M : ModelCategory D)
    (hC : letI := M; cofibrations D = injectiveCofibrations)
    (hW : letI := M; weakEquivalences D = diagramWeakEquivalences) :
    (letI := M; fibrations D = injectiveFibrations) := by
  let := M
  rw [← trivialCofibrations_rlp, trivialCofibrations, hC, hW, injectiveFibrations]

/-- Exact agreement of all classes and lifting characterizations for any projective
model structure on `A^C`. -/
theorem projectiveModel_classes_eq (P : ModelCategory D)
    (hF : letI := P; fibrations D = projectiveFibrations)
    (hW : letI := P; weakEquivalences D = diagramWeakEquivalences) :
    letI := P
    cofibrations D = projectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = projectiveFibrations ∧
      trivialFibrations D = projectiveFibrations ⊓ diagramWeakEquivalences ∧
      trivialFibrations D = componentwise (trivialFibrations A) ∧
      trivialCofibrations D = projectiveCofibrations ⊓ diagramWeakEquivalences ∧
      trivialCofibrations D = projectiveFibrations.llp ∧
      (∀ ⦃X Y : D⦄ (α : X ⟶ Y),
        (Cofibration α ↔ projectiveCofibrations α) ∧
        (Fibration α ↔ projectiveFibrations α) ∧
        (WeakEquivalence α ↔ diagramWeakEquivalences α)) := by
  have hC : (letI := P; cofibrations D = projectiveCofibrations) :=
    cofibrations_eq_projectiveCofibrations_of_fibrations_weakEquivalences P hF hW
  let := P
  refine ⟨hC, hW, hF, ?_, ?_, ?_, ?_, fun X Y α ↦ ?_⟩
  · rw [trivialFibrations, hF, hW]
  · rw [trivialFibrations, hF, hW, projectiveTrivialFibrations_eq]
  · rw [trivialCofibrations, hC, hW]
  · rw [← fibrations_llp, hF]
  · rw [cofibration_iff, fibration_iff, weakEquivalence_iff, hC, hF, hW]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Exact agreement of all classes and lifting characterizations for any injective
model structure on `A^C`. -/
theorem injectiveModel_classes_eq (M : ModelCategory D)
    (hC : letI := M; cofibrations D = injectiveCofibrations)
    (hW : letI := M; weakEquivalences D = diagramWeakEquivalences) :
    letI := M
    cofibrations D = injectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = injectiveFibrations ∧
      trivialCofibrations D = injectiveCofibrations ⊓ diagramWeakEquivalences ∧
      trivialCofibrations D = componentwise (trivialCofibrations A) ∧
      trivialFibrations D = injectiveFibrations ⊓ diagramWeakEquivalences ∧
      trivialFibrations D = injectiveCofibrations.rlp ∧
      (∀ ⦃X Y : D⦄ (α : X ⟶ Y),
        (Cofibration α ↔ injectiveCofibrations α) ∧
        (Fibration α ↔ injectiveFibrations α) ∧
        (WeakEquivalence α ↔ diagramWeakEquivalences α)) := by
  have hF : (letI := M; fibrations D = injectiveFibrations) :=
    fibrations_eq_injectiveFibrations_of_cofibrations_weakEquivalences M hC hW
  let := M
  refine ⟨hC, hW, hF, ?_, ?_, ?_, ?_, fun X Y α ↦ ?_⟩
  · rw [trivialCofibrations, hC, hW]
  · rw [trivialCofibrations, hC, hW, injectiveTrivialCofibrations_eq]
  · rw [trivialFibrations, hF, hW]
  · rw [← cofibrations_rlp, hC]
  · rw [cofibration_iff, fibration_iff, weakEquivalence_iff, hC, hF, hW]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Whenever `A^C` admits an injective model structure and every injective fibration is a
projective fibration, every projective cofibration is an injective cofibration. -/
theorem projectiveCofibrations_le_injectiveCofibrations_of_injectiveModel
    (M : ModelCategory D)
    (hC : letI := M; cofibrations D = injectiveCofibrations)
    (hW : letI := M; weakEquivalences D = diagramWeakEquivalences)
    (hFib : injectiveFibrations (V := V) (C := C) (A := A) ≤ projectiveFibrations) :
    projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations := by
  have hF := fibrations_eq_injectiveFibrations_of_cofibrations_weakEquivalences M hC hW
  let := M
  have hTriv : trivialFibrations D ≤ projectiveFibrations ⊓ diagramWeakEquivalences := by
    rw [trivialFibrations, hF, hW]
    exact inf_le_inf_right _ hFib
  rw [← hC, ← trivialFibrations_llp, projectiveCofibrations]
  exact antitone_llp hTriv

/-- Every projective cofibration is an injective cofibration when `V` has all objects
cofibrant, `A` is locally presentable with model-compatible tensors, cotensors, and
small generating cofibrations. -/
theorem projectiveCofibrations_le_injectiveCofibrations [ModelCategory V]
    [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I : MorphismProperty A) [IsSmall.{w} I] (hI : I.rlp = trivialFibrations A) :
    projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations := by
  have h := projectiveCofibrations_eq_weakSaturation_free (C := C) T S I hI
  let : IsWeaklySaturated.{w} (cofibrations A) := by
    rw [← trivialFibrations_llp]
    infer_instance
  let : IsWeaklySaturated.{w} (injectiveCofibrations (V := V) (C := C) (A := A)) :=
    componentwise_isWeaklySaturated S _
  rw [h]
  apply weakSaturation_le
  unfold evaluationGenerators
  rintro _ _ _ ⟨⟨x, g⟩⟩ y
  let := hV (x ⟶[V] y)
  exact (freeEvaluation_map_component_cofibration T hT x y g.val.hom g.prop).1

/-- Every projective trivial cofibration is an injective trivial cofibration. -/
theorem projectiveTrivialCofibrations_le_injectiveTrivialCofibrations [ModelCategory V]
    [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I : MorphismProperty A) [IsSmall.{w} I] (hI : I.rlp = trivialFibrations A) :
    projectiveCofibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences ≤
      injectiveCofibrations ⊓ diagramWeakEquivalences :=
  inf_le_inf_right _ (projectiveCofibrations_le_injectiveCofibrations T S hV hT I hI)

/-- Every injective trivial fibration is a projective trivial fibration. -/
theorem injectiveTrivialFibrations_le_projectiveTrivialFibrations [ModelCategory V]
    (T : EnrichedTensors V A) (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible) :
    injectiveFibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences ≤
      projectiveFibrations ⊓ diagramWeakEquivalences :=
  inf_le_inf_right _ (injectiveFibrations_le_projectiveFibrations T hV hT)

/-- Any morphism lifting on the right against all injective cofibrations is a
projective trivial fibration (componentwise trivial fibration). -/
theorem injectiveCofibrations_rlp_le_projectiveTrivialFibrations [ModelCategory V]
    (T : EnrichedTensors V A) (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible) :
    (injectiveCofibrations (V := V) (C := C) (A := A)).rlp ≤
      projectiveFibrations ⊓ diagramWeakEquivalences := by
  rw [projectiveTrivialFibrations_eq, ← cofibrations_rlp]
  apply componentwise_rlp_le (fun x ↦ T.freeEvaluation x) (fun x ↦ T.freeEvaluationAdjunction x)
  intro x X Y i hi y
  let := hV (x ⟶[V] y)
  exact (freeEvaluation_map_component_cofibration T hT x y i hi).1

/-- Any morphism lifting on the left against all projective fibrations is an
injective trivial cofibration (componentwise trivial cofibration). -/
theorem projectiveFibrations_llp_le_injectiveTrivialCofibrations [ModelCategory V]
    [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (J : MorphismProperty A) [IsSmall.{w} J] (hJ : J.rlp = fibrations A) :
    (projectiveFibrations (V := V) (C := C) (A := A)).llp ≤
      injectiveCofibrations ⊓ diagramWeakEquivalences := by
  rw [injectiveTrivialCofibrations_eq]
  let : IsLocallyPresentable.{w} D := isLocallyPresentable C T S
  let L := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  have hL : L.rlp = projectiveFibrations := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ]
  rw [← hL, ← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  let : IsWeaklySaturated.{w} (trivialCofibrations A) := by
    rw [← fibrations_llp]
    infer_instance
  let : IsWeaklySaturated.{w} (componentwise (V := V) (C := C) (trivialCofibrations A)) :=
    componentwise_isWeaklySaturated S _
  apply weakSaturation_le
  rintro _ _ _ ⟨⟨x, j⟩⟩ y
  let := hV (x ⟶[V] y)
  have hj : trivialCofibrations A (J.homFamily j) := by
    rw [← fibrations_llp, ← hJ]
    exact le_llp_rlp J _ j.prop
  have h := freeEvaluation_map_component_cofibration T hT x y (J.homFamily j) hj.1
  exact ⟨h.1, h.2 hj.2⟩

/-- The identity adjunction from the projective to the injective model structure on
`A^C` is a Quillen equivalence. -/
theorem identity_quillenEquivalence_enrichedDiagramModels
    (P M : ModelCategory D)
    (hPF : letI := P; fibrations D = projectiveFibrations)
    (hPW : letI := P; weakEquivalences D = diagramWeakEquivalences)
    (hMC : letI := M; cofibrations D = injectiveCofibrations)
    (hMW : letI := M; weakEquivalences D = diagramWeakEquivalences)
    (hCof : projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations) :
    ∃ q : @IsQuillenAdjunction D D _ _ P M _ _ Adjunction.id,
      (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence := by
  have hPC := cofibrations_eq_projectiveCofibrations_of_fibrations_weakEquivalences P hPF hPW
  exact identity_quillenEquivalence_of_cofibrations_le P M
    (by rw [hPC, hMC]; exact hCof) (by rw [hPW, hMW])

/-- Complete agreement between HTT Definition A.3.3.1 and HTT Proposition A.3.3.2
(`exists_enrichedDiagramModelStructures`): all five morphism classes, their trivial
lifting characterizations, all four inclusions, and the identity Quillen equivalence
between the projective and injective model structures. -/
theorem exists_enrichedDiagramModelStructures_classes [ModelCategory V]
    [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ (P M : ModelCategory D),
      (letI := P
       cofibrations D = projectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = projectiveFibrations ∧
       trivialFibrations D = componentwise (trivialFibrations A) ∧
       trivialCofibrations D = projectiveFibrations.llp) ∧
      (letI := M
       cofibrations D = injectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = injectiveFibrations ∧
       trivialCofibrations D = componentwise (trivialCofibrations A) ∧
       trivialFibrations D = injectiveCofibrations.rlp) ∧
      projectiveCofibrations (V := V) (C := C) (A := A) ≤ injectiveCofibrations ∧
      projectiveCofibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences ≤
        injectiveCofibrations ⊓ diagramWeakEquivalences ∧
      injectiveFibrations (V := V) (C := C) (A := A) ≤ projectiveFibrations ∧
      injectiveFibrations (V := V) (C := C) (A := A) ⊓ diagramWeakEquivalences ≤
        projectiveFibrations ⊓ diagramWeakEquivalences ∧
      (∃ q : @IsQuillenAdjunction D D _ _ P M _ _ Adjunction.id,
        (@IsQuillenAdjunction.leftDerived _ _ _ _ P M _ _ _ q).IsEquivalence) := by
  obtain ⟨P, M, _, _, _, _, _, hP, hM⟩ :=
    exists_enrichedDiagramModelStructures (C := C) T S hV hT I J hI hJ
  have hP' := projectiveModel_classes_eq P hP.2.2.1 hP.2.1
  have hM' := injectiveModel_classes_eq M hM.1 hM.2.1
  have hCof := projectiveCofibrations_le_injectiveCofibrations (C := C) T S hV hT I hI
  have hTrivCof := projectiveTrivialCofibrations_le_injectiveTrivialCofibrations (C := C) T S hV hT I hI
  have hFib := injectiveFibrations_le_projectiveFibrations (C := C) T hV hT
  have hTrivFib := injectiveTrivialFibrations_le_projectiveTrivialFibrations (C := C) T hV hT
  exact ⟨P, M,
    ⟨hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2.2.1, hP'.2.2.2.2.2.2.1⟩,
    ⟨hM'.1, hM'.2.1, hM'.2.2.1, hM'.2.2.2.2.1, hM'.2.2.2.2.2.2.1⟩,
    hCof, hTrivCof, hFib, hTrivFib,
    identity_quillenEquivalence_enrichedDiagramModels P M hP.2.2.1 hP.2.1 hM.1 hM.2.1 hCof⟩

end ModelComparison

section RestrictionCompatibility

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

local notation "Dᶜ" => EnrichedFunctorCategory V C A
local notation "Dᵈ" => EnrichedFunctorCategory V D A

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an enriched functor preserves injective cofibrations. -/
theorem restriction_preserves_injectiveCofibrations (f : EnrichedFunctor V C D)
    {F G : Dᵈ} (α : F ⟶ G) (hα : injectiveCofibrations α) :
    injectiveCofibrations ((restriction A f).map α) := fun x ↦ by
  simpa only [restriction_map_component] using hα (f.obj x)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an enriched functor preserves projective fibrations. -/
theorem restriction_preserves_projectiveFibrations (f : EnrichedFunctor V C D)
    {F G : Dᵈ} (α : F ⟶ G) (hα : projectiveFibrations α) :
    projectiveFibrations ((restriction A f).map α) := fun x ↦ by
  simpa only [restriction_map_component] using hα (f.obj x)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an enriched functor preserves diagram weak equivalences. -/
theorem restriction_preserves_diagramWeakEquivalences (f : EnrichedFunctor V C D)
    {F G : Dᵈ} (α : F ⟶ G) (hα : diagramWeakEquivalences α) :
    diagramWeakEquivalences ((restriction A f).map α) := fun x ↦ by
  simpa only [restriction_map_component] using hα (f.obj x)

/-- Restriction along an enriched functor preserves injective trivial cofibrations. -/
theorem restriction_preserves_injectiveTrivialCofibrations (f : EnrichedFunctor V C D)
    {F G : Dᵈ} (α : F ⟶ G)
    (hα : (injectiveCofibrations ⊓ diagramWeakEquivalences) α) :
    (injectiveCofibrations ⊓ diagramWeakEquivalences) ((restriction A f).map α) :=
  ⟨restriction_preserves_injectiveCofibrations f α hα.1,
    restriction_preserves_diagramWeakEquivalences f α hα.2⟩

/-- Restriction along an enriched functor preserves projective trivial fibrations. -/
theorem restriction_preserves_projectiveTrivialFibrations (f : EnrichedFunctor V C D)
    {F G : Dᵈ} (α : F ⟶ G)
    (hα : (projectiveFibrations ⊓ diagramWeakEquivalences) α) :
    (projectiveFibrations ⊓ diagramWeakEquivalences) ((restriction A f).map α) :=
  ⟨restriction_preserves_projectiveFibrations f α hα.1,
    restriction_preserves_diagramWeakEquivalences f α hα.2⟩

/-- Enriched left Kan extension preserves projective cofibrations directly from the
Definition A.3.3.1 lifting characterization. -/
theorem extensionLeft_preserves_projectiveCofibrations [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    {F G : Dᶜ} (α : F ⟶ G) (hα : projectiveCofibrations α) :
    projectiveCofibrations ((extensionLeft T S f).map α) := by
  rw [projectiveCofibrations_iff] at hα ⊢
  intro X Y p hp hw
  exact ((extensionLeftAdjunction T S f).hasLiftingProperty_iff α p).2
    (hα _ (restriction_preserves_projectiveFibrations f p hp)
      (restriction_preserves_diagramWeakEquivalences f p hw))

/-- Enriched left Kan extension preserves maps lifting on the left against projective
fibrations (projective trivial cofibrations). -/
theorem extensionLeft_preserves_projectiveFibrations_llp [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    {F G : Dᶜ} (α : F ⟶ G)
    (hα : (projectiveFibrations (V := V) (C := C) (A := A)).llp α) :
    (projectiveFibrations (V := V) (C := D) (A := A)).llp ((extensionLeft T S f).map α) :=
  fun _ _ p hp ↦ ((extensionLeftAdjunction T S f).hasLiftingProperty_iff α p).2
    (hα _ (restriction_preserves_projectiveFibrations f p hp))

/-- Enriched right Kan extension preserves injective fibrations directly from the
Definition A.3.3.1 lifting characterization. -/
theorem extensionRight_preserves_injectiveFibrations [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    {F G : Dᶜ} (α : F ⟶ G) (hα : injectiveFibrations α) :
    injectiveFibrations ((extensionRight T S f).map α) := by
  rw [injectiveFibrations_iff] at hα ⊢
  intro X Y i hi hw
  exact ((extensionRightAdjunction T S f).hasLiftingProperty_iff i α).1
    (hα _ (restriction_preserves_injectiveCofibrations f i hi)
      (restriction_preserves_diagramWeakEquivalences f i hw))

/-- Enriched right Kan extension preserves maps lifting on the right against injective
cofibrations (injective trivial fibrations). -/
theorem extensionRight_preserves_injectiveCofibrations_rlp [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    {F G : Dᶜ} (α : F ⟶ G)
    (hα : (injectiveCofibrations (V := V) (C := C) (A := A)).rlp α) :
    (injectiveCofibrations (V := V) (C := D) (A := A)).rlp ((extensionRight T S f).map α) :=
  fun _ _ i hi ↦ ((extensionRightAdjunction T S f).hasLiftingProperty_iff i α).1
    (hα _ (restriction_preserves_injectiveCofibrations f i hi))

/-- Complete agreement between HTT Definition A.3.3.1 and HTT Proposition A.3.3.7
(`exists_enrichedDiagramRestrictionQuillen`): all five morphism classes of both
the projective and injective model structures on `A^C` and `A^D` match the two
restriction Quillen adjunctions. -/
theorem exists_enrichedDiagramRestrictionQuillen_classes [ModelCategory V]
    [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (f : EnrichedFunctor V C D)
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    (∃ (Pc : ModelCategory Dᶜ) (Pd : ModelCategory Dᵈ),
      letI := Pc
      letI := Pd
      cofibrations Dᶜ = projectiveCofibrations ∧ cofibrations Dᵈ = projectiveCofibrations ∧
      fibrations Dᶜ = projectiveFibrations ∧ fibrations Dᵈ = projectiveFibrations ∧
      weakEquivalences Dᶜ = diagramWeakEquivalences ∧ weakEquivalences Dᵈ = diagramWeakEquivalences ∧
      IsQuillenAdjunction (extensionLeftAdjunction T S f)) ∧
    (∃ (Ic : ModelCategory Dᶜ) (Id : ModelCategory Dᵈ),
      letI := Ic
      letI := Id
      cofibrations Dᶜ = injectiveCofibrations ∧ cofibrations Dᵈ = injectiveCofibrations ∧
      fibrations Dᶜ = injectiveFibrations ∧ fibrations Dᵈ = injectiveFibrations ∧
      weakEquivalences Dᶜ = diagramWeakEquivalences ∧ weakEquivalences Dᵈ = diagramWeakEquivalences ∧
      IsQuillenAdjunction (extensionRightAdjunction T S f)) := by
  obtain ⟨⟨Pc, Pd, hfc, hfd, hwc, hwd, hqP⟩, ⟨Ic, Id, hcc, hcd, hwIc, hwId, hqI⟩⟩ :=
    exists_enrichedDiagramRestrictionQuillen T S f hV hT I J hI hJ
  refine ⟨⟨Pc, Pd,
      cofibrations_eq_projectiveCofibrations_of_fibrations_weakEquivalences Pc hfc hwc,
      cofibrations_eq_projectiveCofibrations_of_fibrations_weakEquivalences Pd hfd hwd,
      hfc, hfd, hwc, hwd, hqP⟩,
    ⟨Ic, Id, hcc, hcd,
      fibrations_eq_injectiveFibrations_of_cofibrations_weakEquivalences Ic hcc hwIc,
      fibrations_eq_injectiveFibrations_of_cofibrations_weakEquivalences Id hcd hwId,
      hwIc, hwId, hqI⟩⟩

end RestrictionCompatibility

end HigherToposTheory.EnrichedFunctorCategory
