module

public import HigherToposTheory.Chapter1.EnrichedModelLiftingCriteria
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimitRecognition
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation
public import HigherToposTheory.Chapter3.EnrichedModel.InvertibleEdgeExtension
public import HigherToposTheory.Chapter3.EnrichedModel.LocalFibrations

/-!
# The invertibility hypothesis and excellent model categories

HTT Notation A.3.2.11 and
[Definition A.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=880), printed p. 862, and
[HTT Definition A.3.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881),
printed p. 863, April 2017.

`InvertibilityHypothesis V` states condition (∗) of A.3.2.12 for the cofibrations and
weak equivalences of A.3.2.4 without choosing a model structure on enriched categories.
It agrees with `EnrichedInvertibility` for every model structure with these classes.

`IsExcellentModelCategory V` has the printed axioms (A1)–(A5) as fields. Definition
A.3.2.12 is made only for monoidal model categories satisfying the hypotheses of
A.3.2.4, one of which is that every object is cofibrant. That hypothesis is part of (A5)
here. Remark A.3.2.17 infers it from (A2), but (A1)–(A4) do not imply it, see
`SquareZeroCofibrancy.satisfiesAxioms_without_allObjectsCofibrant`.

HTT Definition A.3.1.2 also requires the monoidal structure to be closed. This is not a
field. It follows from (A1) and (A4) by the adjoint functor theorem, since `V` is
presentable and `X ⊗ -` preserves small colimits.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w u

attribute [local instance] enrichedCategory

section WalkingIsomorphism

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- HTT Notation A.3.2.11: the walking isomorphism has exactly two objects. -/
theorem walkingIsomorphism_obj_eq (z : walkingIsomorphism.{w} V) :
    z = WalkingIsomorphismObject.source ∨ z = WalkingIsomorphismObject.target := by
  change WalkingIsomorphismObject V at z
  cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Category.{w} V] [MonoidalCategory V] in
/-- The two objects of the walking isomorphism are distinct. -/
theorem walkingIsomorphism_source_ne_target :
    (WalkingIsomorphismObject.source : WalkingIsomorphismObject.{w} V) ≠ .target := by
  rintro ⟨⟩

/-- HTT Notation A.3.2.11: every mapping object of the walking isomorphism is the unit. -/
theorem walkingIsomorphism_hom (x y : walkingIsomorphism.{w} V) : (x ⟶[V] y) = 𝟙_ V := rfl

/-- The identities of the walking isomorphism are the identity of the unit. -/
theorem walkingIsomorphism_eId (x : walkingIsomorphism.{w} V) : eId V x = 𝟙 (𝟙_ V) := rfl

/-- Composition in the walking isomorphism is the canonical map `1 ⊗ 1 ⟶ 1`. -/
theorem walkingIsomorphism_eComp (x y z : walkingIsomorphism.{w} V) :
    eComp V x y z = (λ_ (𝟙_ V)).hom := rfl

end WalkingIsomorphism

section Invertibility

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The maps `∅ ⟶ [0]` and `[1]_S ⟶ [1]_T` for all cofibrations `S ⟶ T` of the base. -/
inductive enrichedCells : MorphismProperty (EnrichedCat.{w, u, w} V) where
  | object : enrichedCells (addObject V)
  | hom {S T : V} (i : S ⟶ T) (hi : Cofibration i) : enrichedCells (walkingArrowMap i)

/-- The cofibrations of enriched categories, described by lifting. By
`weakSaturation_eq_enrichedCofibrations` this is the weakly saturated class of A.3.2.4. -/
def enrichedCofibrations : MorphismProperty (EnrichedCat.{w, u, w} V) :=
  (enrichedCells V).rlp.llp

variable {V}

/-- The right lifting property against all cells: surjectivity on objects and a
trivial fibration on each mapping object. -/
theorem enrichedCells_rlp_iff {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) :
    (enrichedCells V).rlp F ↔
      Function.Surjective F.obj ∧ ∀ x y : C, trivialFibrations V (F.map x y) := by
  constructor
  · intro h
    refine ⟨surjective_of_lifts_addObject V F (h _ .object), fun x y ↦ ?_⟩
    rw [← cofibrations_rlp]
    exact fun S T i hi ↦ lifts_on_hom_of_lifts_walkingArrow F i
      (h _ (.hom i ((cofibration_iff i).2 hi))) x y
  · rintro ⟨hs, hm⟩ A B g (_ | ⟨i, hi⟩)
    · let i : ∀ k : PEmpty.{w + 1}, (k.elim : V) ⟶ k.elim := fun k ↦ k.elim
      refine (ObjectFirst.mixedGenerators_rlp i F).2 ⟨hs, ?_⟩ _ ⟨none⟩
      rintro x y S T _ ⟨k⟩
      exact k.elim
    · refine walkingArrow_lifting_of_hom_lifting i F fun x y ↦ ?_
      have h := hm x y
      rw [← cofibrations_rlp] at h
      exact h _ ((cofibration_iff i).1 hi)

/-- The class of A.3.2.4 (C) does not depend on the chosen generators of the
cofibrations of the base. -/
theorem weakSaturation_eq_enrichedCofibrations [IsLocallyPresentable.{w} V]
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorLeft Z)]
    [∀ Z : V, PreservesColimitsOfSize.{w, w} (tensorRight Z)]
    {I : Type w} {A B : I → V} (i : ∀ k, A k ⟶ B k)
    (hI : weakSaturation.{w} (ofHoms i) = cofibrations V) :
    weakSaturation.{w} (sourceCofibrationGenerators i) = enrichedCofibrations V := by
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} V) :=
    EnrichedCocompleteness.locallyPresentable
  have : IsSmall.{w} (sourceCofibrationGenerators i) := enrichedGenerators_small.{w, w, u, w} A B i
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, enrichedCofibrations]
  congr 1
  ext C D F
  rw [enrichedCells_rlp_iff]
  refine (ObjectFirst.mixedGenerators_rlp i F).trans
    (and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_)
  rw [← rlp_weakSaturation.{w}, hI, cofibrations_rlp]

variable (V) in
/-- HTT Definition A.3.2.12, condition (∗). Let `f` be a cofibration out of `[1]_S`
classifying a morphism of `C` that is invertible in the homotopy category, and take any
pushout of the inclusion of `[1]_S` in the walking isomorphism along `f`. Then the map
from `C` to the pushout is a weak equivalence of enriched categories. -/
def InvertibilityHypothesis [(weakEquivalences V).IsMonoidal] : Prop :=
  ∀ ⦃C : EnrichedCat.{w, u, w} V⦄ (f : walkingArrow (𝟙_ V) ⟶ C), enrichedCofibrations V f →
    IsEnrichedEquivalence (homotopyBase V)
      (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) →
    ∀ ⦃P : EnrichedCat.{w, u, w} V⦄ (h : walkingIsomorphism V ⟶ P) (j : C ⟶ P),
      IsPushout (walkingArrowToIsomorphism V) f h j → enrichedWeakEquivalences V j

/-- For every model structure on enriched categories with the classes of A.3.2.4,
the invertibility hypothesis is the condition used in the Book's later results. -/
theorem enrichedInvertibility_iff_invertibilityHypothesis [(weakEquivalences V).IsMonoidal]
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    (hC : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V)
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V) :
    EnrichedInvertibility (V := V) ↔ InvertibilityHypothesis V := by
  constructor
  · intro H C f hf he P h j sq
    have : Cofibration f := (cofibration_iff f).2 (hC ▸ hf)
    have : IsIso (localizedClassifiedEdge f) := he
    have := H f
    rw [← hW, ← weakEquivalence_iff, ← sq.inr_isoPushout_inv]
    infer_instance
  · intro H C f hf he
    rw [weakEquivalence_iff, hW]
    exact H f (hC ▸ (cofibration_iff f).1 hf) he _ _ (IsPushout.of_hasPushout _ _)

end Invertibility

/-- HTT Definition A.3.2.16. A symmetric monoidal category with a model structure is
excellent if it satisfies the axioms (A1)–(A5). -/
structure IsExcellentModelCategory (V : Type u) [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] [ModelCategory V] : Prop where
  /-- (A1): the category is presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{w} V
  /-- (A1): the cofibrations are the weakly saturated class of a set. -/
  exists_cofibrationGenerators :
    ∃ (I : MorphismProperty V) (_ : IsSmall.{w} I), cofibrations V = weakSaturation.{w} I
  /-- (A1): the trivial cofibrations are the weakly saturated class of a set. -/
  exists_trivialCofibrationGenerators :
    ∃ (J : MorphismProperty V) (_ : IsSmall.{w} J), trivialCofibrations V = weakSaturation.{w} J
  /-- (A2): every monomorphism is a cofibration. -/
  monomorphisms_le_cofibrations : monomorphisms V ≤ cofibrations V
  /-- (A2): the cofibrations are stable under products. -/
  cofibrations_isStableUnderProducts :
    ∀ K : Type w, (cofibrations V).IsStableUnderProductsOfShape K
  /-- (A3): the weak equivalences are stable under filtered colimits. -/
  weakEquivalences_isStableUnderFilteredColimits :
    (weakEquivalences V).IsStableUnderFilteredColimits.{w, w}
  /-- (A4): the tensor product is a left Quillen bifunctor. -/
  isLeftQuillenBifunctor_tensor : IsLeftQuillenBifunctor (curriedTensor V)
  /-- (A5), the hypothesis of A.3.2.4 that is needed to state it: every object is
  cofibrant. In particular the unit is cofibrant. -/
  allCofibrant : ∀ X : V, IsCofibrant X
  /-- (A5): the invertibility hypothesis. The first three clauses follow from (A4) and
  the cofibrancy of all objects, and they are what the statement of (∗) uses. -/
  invertibility : ∃ (_ : (weakEquivalences V).IsMonoidal)
    (_ : ∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X))
    (_ : ∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)),
    InvertibilityHypothesis V

namespace IsExcellentModelCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V] (h : IsExcellentModelCategory V)

include h

/-! ### The hypotheses of A.3.2.4 in the form used by the enriched model theorems -/

theorem preservesColimits_tensorLeft (X : V) : PreservesColimitsOfSize.{w, w} (tensorLeft X) :=
  h.isLeftQuillenBifunctor_tensor.1 X

theorem preservesColimits_tensorRight (X : V) : PreservesColimitsOfSize.{w, w} (tensorRight X) :=
  h.isLeftQuillenBifunctor_tensor.2.1 X

theorem cofibration_pushoutProduct (P Q : Arrow V) (hP : Cofibration P.hom)
    (hQ : Cofibration Q.hom) : Cofibration (P □ Q).hom :=
  (h.isLeftQuillenBifunctor_tensor.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).1

theorem weakEquivalence_pushoutProduct_left (P Q : Arrow V) (hP : Cofibration P.hom)
    (hQ : Cofibration Q.hom) (hw : WeakEquivalence P.hom) : WeakEquivalence (P □ Q).hom :=
  (weakEquivalence_iff _).2
    ((h.isLeftQuillenBifunctor_tensor.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inl hw)).2

theorem weakEquivalence_pushoutProduct_right (P Q : Arrow V) (hP : Cofibration P.hom)
    (hQ : Cofibration Q.hom) (hw : WeakEquivalence Q.hom) : WeakEquivalence (P □ Q).hom :=
  (weakEquivalence_iff _).2
    ((h.isLeftQuillenBifunctor_tensor.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inr hw)).2

/-- The localization at the weak equivalences is monoidal. -/
theorem weakEquivalences_isMonoidal : (weakEquivalences V).IsMonoidal :=
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  weakEquivalences_isMonoidal_of_pushoutProduct h.allCofibrant
    h.weakEquivalence_pushoutProduct_left h.weakEquivalence_pushoutProduct_right

/-- Small families of generators for the four classes of the base, in the forms
required by `exists_enrichedModelCategory` and the results on enriched diagrams. -/
theorem exists_generators :
    ∃ (I : Type w) (A B : I → V) (i : ∀ k, A k ⟶ B k) (J : MorphismProperty V)
      (_ : IsSmall.{w} J),
      weakSaturation.{w} (ofHoms i) = cofibrations V ∧
      (ofHoms i).rlp = trivialFibrations V ∧
      weakSaturation.{w} J = trivialCofibrations V ∧ J.rlp = fibrations V := by
  obtain ⟨I', hI', hI⟩ := h.exists_cofibrationGenerators
  obtain ⟨J, hJ', hJ⟩ := h.exists_trivialCofibrationGenerators
  obtain ⟨I, A, B, i, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} I').1 hI'
  refine ⟨I, A, B, i, J, hJ', hI.symm, ?_, hJ.symm, ?_⟩
  · rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp]
  · rw [← rlp_weakSaturation.{w}, ← hJ, trivialCofibrations_rlp]

section EnrichedModel

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

/-- (A5) for any proofs of the conditions used to state it. -/
theorem invertibilityHypothesis : InvertibilityHypothesis V :=
  h.invertibility.elim fun _ h₁ ↦ h₁.elim fun _ h₂ ↦ h₂.elim fun _ H ↦ H

/-- (A5) in the form used by the Book, for every model structure on enriched categories
with the classes of A.3.2.4. -/
theorem enrichedInvertibility [ModelCategory (EnrichedCat.{w, u, w} V)]
    (hC : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V)
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V) :
    EnrichedInvertibility (V := V) :=
  (enrichedInvertibility_iff_invertibilityHypothesis hC hW).2 h.invertibilityHypothesis

/-- HTT Proposition A.3.2.4 for an excellent base, together with (A5) for the
resulting model structure on enriched categories. -/
theorem exists_enrichedModel :
    ∃ M : ModelCategory (EnrichedCat.{w, u, w} V), letI := M
      cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V ∧
      weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V ∧
      IsLeftProper (EnrichedCat.{w, u, w} V) ∧
      (∃ (J : MorphismProperty (EnrichedCat.{w, u, w} V)) (_ : IsSmall.{w} J),
        trivialCofibrations _ = weakSaturation.{w} J) ∧
      EnrichedInvertibility (V := V) := by
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.weakEquivalences_isStableUnderFilteredColimits
  obtain ⟨I, A, B, i, J, _, hI, _, _, hJ⟩ := h.exists_generators
  obtain ⟨_, _, M, hP, hC, hW, _, hJ'⟩ := exists_enrichedModelCategory i J hI hJ h.allCofibrant
    h.cofibration_pushoutProduct h.weakEquivalence_pushoutProduct_left
    h.weakEquivalence_pushoutProduct_right
  let := M
  have hC' : cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V :=
    hC.trans (weakSaturation_eq_enrichedCofibrations i hI)
  exact ⟨M, hC', hW, hP, hJ', h.enrichedInvertibility hC' hW⟩

/-- The model structure of HTT Proposition A.3.2.4 on categories enriched in an
excellent model category. -/
@[instance_reducible]
noncomputable def enrichedModel : ModelCategory (EnrichedCat.{w, u, w} V) :=
  h.exists_enrichedModel.choose

theorem enrichedModel_cofibrations : letI := h.enrichedModel
    cofibrations (EnrichedCat.{w, u, w} V) = enrichedCofibrations V :=
  h.exists_enrichedModel.choose_spec.1

theorem enrichedModel_weakEquivalences : letI := h.enrichedModel
    weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V :=
  h.exists_enrichedModel.choose_spec.2.1

theorem enrichedModel_isLeftProper : letI := h.enrichedModel
    IsLeftProper (EnrichedCat.{w, u, w} V) :=
  h.exists_enrichedModel.choose_spec.2.2.1

theorem enrichedModel_enrichedInvertibility : letI := h.enrichedModel
    EnrichedInvertibility (V := V) :=
  h.exists_enrichedModel.choose_spec.2.2.2.2

/-! ### Results of the Book from the single hypothesis -/

/-- Fibrant enriched categories over an excellent base are locally fibrant. This is one
implication of HTT Theorem A.3.2.24 (1). -/
theorem isLocallyFibrant_of_isFibrant (C : EnrichedCat.{w, u, w} V)
    (hC : letI := h.enrichedModel; IsFibrant C) : IsLocallyFibrant V C := by
  let := h.enrichedModel
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  obtain ⟨I, A, B, i, _, _, hI, _⟩ := h.exists_generators
  exact fun x y ↦ isFibrant_enrichedHom hI
    (h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm)
    h.enrichedModel_weakEquivalences C x y

/-- HTT Lemma A.3.5.3 for an excellent base: a morphism of a fibrant enriched category
is an equivalence exactly when it extends to the replacement `E` of the walking
isomorphism. -/
theorem isEnrichedEquivalence_iff_exists_extension :
    letI := h.enrichedModel
    ∀ {E C : EnrichedCat.{w, u, w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V) (_ : i ≫ e = walkingArrowToIsomorphism V)
      [Cofibration i] [WeakEquivalence e] [IsFibrant C] (f : walkingArrow (𝟙_ V) ⟶ C),
      IsEnrichedEquivalence (homotopyBase V)
        (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) ↔ ∃ j : E ⟶ C, i ≫ j = f := by
  let := h.enrichedModel
  intro E C i e he _ _ _ f
  exact localizedClassifiedEdge_isIso_iff_exists_extension h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility i e he f

/-- HTT Corollary A.3.2.28 for an excellent base. If the cone extended along `β`
exhibits a homotopy limit, then the given cone exhibits one exactly when its cones of
mapping objects do. -/
theorem isHomotopyLimit_iff_homCones {J : Type w} [SmallCategory J] [HasLimitsOfShape J V]
    {D : J ⥤ EnrichedCat.{w, u, w} V} (c : Cone D) {B : EnrichedCat.{w, u, w} V} (β : B ⟶ c.pt) :
    letI := h.enrichedModel
    letI := hasLimitsOfShape_enrichedCat (J := J) (V := V)
    IsHomotopyLimit (c.extend β) →
      (IsHomotopyLimit c ↔ ∀ x y : c.pt, IsHomotopyLimit (originalHomCone c x y)) := by
  let := h.enrichedModel
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  obtain ⟨I, A, B', i, F, _, hI, _, _, hF⟩ := h.exists_generators
  exact isHomotopyLimit_iff_originalHomCones F hI hF
    ((weakSaturation_eq_enrichedCofibrations i hI).trans h.enrichedModel_cofibrations.symm)
    h.enrichedModel_weakEquivalences c β

end EnrichedModel

end IsExcellentModelCategory

end HigherToposTheory.EnrichedModel
