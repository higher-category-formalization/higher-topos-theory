module

public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory

/-!
# The invertibility hypothesis can be tested on fibrant categories

[HTT Remark A.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=880),
April 2017, printed p. 862. Let `i : [1]_S → C` classify a morphism `f` and let
`F : C → C'` be a trivial cofibration. The induced map `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` of strict
pushouts along `[1]_S → [1]^~_S` is a pushout of `F`, hence a trivial cofibration and in
particular a weak equivalence. So condition (∗) of Definition A.3.2.12 holds for `(C, f)`
exactly when it holds for `(C', F(f))`. Factoring `C → ∗` as a trivial cofibration followed
by a fibration gives a fibrant `C'`, so the invertibility hypothesis only needs to be checked
on fibrant enriched categories.

The source deduces that the comparison is a weak equivalence from left properness of `Cat_S`.
The cobase change of a trivial cofibration is used here instead, so these statements hold for
every model structure on enriched categories, with no properness hypothesis.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]

local notation "w₁" => walkingArrowToIsomorphism V

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. The comparison `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` of the strict pushouts along
`[1]_S → [1]^~_S` is a pushout of `F`. -/
theorem isPushout_derivedInversionMap {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') :
    IsPushout F (pushout.inr w₁ f) (pushout.inr w₁ (f ≫ F)) (derivedInversionMap w₁ f F) :=
  ((IsPushout.of_hasPushout w₁ (f ≫ F)).flip).of_left' ((IsPushout.of_hasPushout w₁ f).flip)

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the comparison
`C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is a trivial cofibration. -/
theorem trivialCofibrations_derivedInversionMap {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    trivialCofibrations _ (derivedInversionMap w₁ f F) :=
  (trivialCofibrations _).of_isPushout (isPushout_derivedInversionMap f F).flip
    (mem_trivialCofibrations F)

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the comparison
`C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is a weak equivalence. -/
theorem weakEquivalence_derivedInversionMap_of_trivialCofibration
    {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    WeakEquivalence (derivedInversionMap w₁ f F) :=
  ((mem_trivialCofibrations_iff _).1 (trivialCofibrations_derivedInversionMap f F)).2

/-- HTT Remark A.3.2.13, for the weak equivalences of A.3.2.1: along a trivial cofibration
`F : C → C'`, the comparison `C⟨f⁻¹⟩ → C'⟨F(f)⁻¹⟩` is an equivalence of enriched
categories. -/
theorem enrichedWeakEquivalences_derivedInversionMap
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    enrichedWeakEquivalences V (derivedInversionMap w₁ f F) := by
  rw [← hW, ← weakEquivalence_iff]
  exact weakEquivalence_derivedInversionMap_of_trivialCofibration f F

omit [ModelCategory V] [(weakEquivalences V).IsMonoidal] in
/-- HTT Remark A.3.2.13. Along a trivial cofibration `F : C → C'`, the conclusion of
condition (∗) holds for `f` exactly when it holds for `F(f)`. -/
theorem weakEquivalence_inr_iff_of_trivialCofibration {C C' : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    WeakEquivalence (pushout.inr w₁ f) ↔ WeakEquivalence (pushout.inr w₁ (f ≫ F)) := by
  let : WeakEquivalence (derivedInversionMap w₁ f F) :=
    weakEquivalence_derivedInversionMap_of_trivialCofibration f F
  have fac := inr_derivedInversionMap w₁ f F
  constructor
  · intro _
    let : WeakEquivalence (pushout.inr w₁ f ≫ derivedInversionMap w₁ f F) := inferInstance
    rw [fac] at this
    exact weakEquivalence_of_precomp_of_fac (f := F) rfl
  · intro _
    let : WeakEquivalence (F ≫ pushout.inr w₁ (f ≫ F)) := inferInstance
    rw [← fac] at this
    exact weakEquivalence_of_postcomp_of_fac (g := derivedInversionMap w₁ f F) rfl

/-- HTT Remark A.3.2.13. Let `f` be a cofibration classifying a morphism and `F : C → C'` a
trivial cofibration. Then `F(f)` is again a cofibration, it is invertible in the homotopy
category exactly when `f` is, and assertion (∗) holds for `(C, f)` if and only if it holds for
`(C', F(f))`. -/
theorem invertibilityCondition_iff_of_trivialCofibration
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    {C C' : EnrichedCat.{w,u,w} V} (f : walkingArrow (𝟙_ V) ⟶ C) [Cofibration f]
    (F : C ⟶ C') [Cofibration F] [WeakEquivalence F] :
    Cofibration (f ≫ F) ∧
      (IsIso (localizedClassifiedEdge (f ≫ F)) ↔ IsIso (localizedClassifiedEdge f)) ∧
      ((IsIso (localizedClassifiedEdge f) → WeakEquivalence (pushout.inr w₁ f)) ↔
        (IsIso (localizedClassifiedEdge (f ≫ F)) →
          WeakEquivalence (pushout.inr w₁ (f ≫ F)))) := by
  have hiso := isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f F
  refine ⟨inferInstance, hiso, ?_⟩
  rw [hiso, weakEquivalence_inr_iff_of_trivialCofibration f F]

/-- HTT Remark A.3.2.13: the strict invertibility condition holds as soon as it holds for
fibrant enriched categories. The fibrant category is obtained from the model factorization
of `C → ∗` into a trivial cofibration and a fibration. -/
theorem enrichedInvertibility_iff_fibrant
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) :
    EnrichedInvertibility (V := V) ↔
      ∀ {C : EnrichedCat.{w,u,w} V} [IsFibrant C] (f : walkingArrow (𝟙_ V) ⟶ C)
        [Cofibration f] [IsIso (localizedClassifiedEdge f)],
        WeakEquivalence (pushout.inr w₁ f) := by
  refine ⟨fun h _ _ f _ _ ↦ h f, fun h C f _ _ ↦ ?_⟩
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from C)
  let : Cofibration d.i := ((mem_trivialCofibrations_iff _).1 d.hi).1
  let : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).1 d.hi).2
  let : Fibration d.p := (fibration_iff _).2 d.hp
  let : IsFibrant d.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from d.Z) d.p]
    infer_instance
  let : IsIso (localizedClassifiedEdge (f ≫ d.i)) :=
    (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW f d.i).2 inferInstance
  exact (weakEquivalence_inr_iff_of_trivialCofibration f d.i).2 (h (f ≫ d.i))

/-- HTT Remark A.3.2.13 for condition (∗) as stated in Definition A.3.2.12: to test the
invertibility hypothesis, only fibrant enriched categories need to be checked. -/
theorem invertibilityHypothesis_iff_fibrant
    (hC : cofibrations (EnrichedCat.{w,u,w} V) = enrichedCofibrations V)
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V) :
    InvertibilityHypothesis V ↔
      ∀ ⦃C : EnrichedCat.{w,u,w} V⦄ [IsFibrant C] (f : walkingArrow (𝟙_ V) ⟶ C),
        enrichedCofibrations V f →
        IsEnrichedEquivalence (homotopyBase V)
          (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) →
        ∀ ⦃P : EnrichedCat.{w,u,w} V⦄ (h : walkingIsomorphism V ⟶ P) (j : C ⟶ P),
          IsPushout (walkingArrowToIsomorphism V) f h j → enrichedWeakEquivalences V j := by
  rw [← enrichedInvertibility_iff_invertibilityHypothesis hC hW,
    enrichedInvertibility_iff_fibrant hW]
  constructor
  · intro H C _ f hf he P h j sq
    have : Cofibration f := (cofibration_iff f).2 (hC ▸ hf)
    have : IsIso (localizedClassifiedEdge f) := he
    have := H f
    rw [← hW, ← weakEquivalence_iff, ← sq.inr_isoPushout_inv]
    infer_instance
  · intro H C _ f hf he
    rw [weakEquivalence_iff, hW]
    exact H f (hC ▸ (cofibration_iff f).1 hf) he _ _ (IsPushout.of_hasPushout _ _)

end

end HigherToposTheory.EnrichedModel
