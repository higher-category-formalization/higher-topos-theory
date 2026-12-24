module

public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter1.EnrichedDiagramGoodCellDescent
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Model structures on enriched diagrams

The projective construction uses small free generating families, with the
pointwise preservation of trivial cofibrations supplied by tensoring.
The injective construction takes small generating families for the
componentwise left classes as input.
-/

public section

noncomputable section

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

universe u v w a h

namespace HigherToposTheory.EnrichedTensors

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  [ModelCategory V] [ModelCategory A] (T : EnrichedTensors V A)

/-- The pushout-product axiom for the tensor bifunctor of the given enrichment. -/
@[expose] def IsModelCompatible : Prop :=
  ∀ ⦃X Y : A⦄ ⦃K L : V⦄ (i : X ⟶ Y) (j : K ⟶ L) (P : T.tensorBifunctor.PushoutObjObj i j),
    cofibrations A i → cofibrations V j →
    cofibrations A P.ι ∧
      ((weakEquivalences A i ∨ weakEquivalences V j) → weakEquivalences A P.ι)

/-- Tensoring the supplied coefficient map with a cofibrant enriching object
preserves cofibrations and trivial cofibrations. -/
theorem tensorCoefficient_model (hT : T.IsModelCompatible) (K : V) [IsCofibrant K]
    {X Y : A} (i : X ⟶ Y) (hi : cofibrations A i) :
    cofibrations A ((T.tensorCoefficient K).map i) ∧
      (weakEquivalences A i → weakEquivalences A ((T.tensorCoefficient K).map i)) := by
  let (Z : A) : (T.tensorBifunctor.obj Z).IsLeftAdjoint :=
    (T.tensorParameterAdjunction Z).isLeftAdjoint
  let j := initial.to K
  let P := Functor.PushoutObjObj.ofIsInitialRight T.tensorBifunctor i j initialIsInitial
  have hj : cofibrations V j := (cofibration_iff j).mp inferInstance
  exact ⟨(hT i j P hi hj).1, fun hw ↦ (hT i j P hi hj).2 (Or.inl hw)⟩

end HigherToposTheory.EnrichedTensors

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

local notation "D" => EnrichedFunctorCategory V C A

/-- A weakly saturated property of target maps is weakly saturated on the components
of actual enriched natural transformations. -/
theorem componentwise_isWeaklySaturated (S : EnrichedCotensors V A)
    [HasColimitsOfSize.{w, w} A] (P : MorphismProperty A) [IsWeaklySaturated.{w} P] :
    IsWeaklySaturated.{w} (componentwise (V := V) (C := C) P) := by
  let (x : C) : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  let (x : C) : PreservesFiniteColimits (evaluation (V := V) (A := A) x) :=
    PreservesColimitsOfSize.preservesFiniteColimits (evaluation x)
  refine
    { of_isPushout := fun sq hf x ↦ P.of_isPushout (sq.map (evaluation x)) (hf x)
      isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ ?_
      isStableUnderCoproductsOfShape := fun J ↦ ?_ }
  · rw [isStableUnderTransfiniteCompositionOfShape_iff]
    rintro X Y f ⟨hf⟩ x
    let E : D ⥤ A := evaluation x
    let : PreservesWellOrderContinuousOfShape J E := ⟨fun _ _ ↦ inferInstance⟩
    exact P.transfiniteCompositionsOfShape_le J _
      (transfiniteCompositionsOfShape_map_of_preserves J E f
        ⟨hf.ofLE (fun _ _ _ h ↦ h x : componentwise P ≤ P.inverseImage E)⟩)
  · constructor
    intro X₁ X₂ c₁ c₂ h₁ h₂ f hf g hg x
    let E : D ⥤ A := evaluation x
    exact IsStableUnderColimitsOfShape.condition (W := P) (X₁ ⋙ E) (X₂ ⋙ E)
      (E.mapCocone c₁) (E.mapCocone c₂) (isColimitOfPreserves E h₁)
      (isColimitOfPreserves E h₂) (Functor.whiskerRight f E) (fun j ↦ hf j x)
      (E.map g) (fun j ↦ by
        simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← E.map_comp, hg])

/-- The bounded family used in HTT Lemma A.3.3.3 consists of original enriched
transformations. Its saturation is contained in the pointwise class and agrees with
it on arrows between objects presentable at the chosen rank. -/
theorem exists_boundedEnrichedDiagramGenerators (S : EnrichedCotensors V A)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable A κ]
    (T : EnrichedTensors V A) (G : MorphismProperty A) :
    ∃ (K : MorphismProperty D) (_ : IsSmall.{w} K),
      weakSaturation.{w} K ≤ componentwise (weakSaturation.{w} G) ∧
      (∀ ⦃F H : D⦄ (f : F ⟶ H),
        K.isoClosure f ↔ IsCardinalPresentable F κ ∧ IsCardinalPresentable H κ ∧
          componentwise (weakSaturation.{w} G) f) ∧
      (∀ ⦃F H : D⦄ (f : F ⟶ H), IsCardinalPresentable F κ → IsCardinalPresentable H κ →
        (weakSaturation.{w} K f ↔ componentwise (weakSaturation.{w} G) f)) := by
  let : IsCardinalLocallyPresentable D κ := isCardinalLocallyPresentable C T κ S
  let W : MorphismProperty D := componentwise (weakSaturation.{w} G)
  let : IsWeaklySaturated.{w} W := componentwise_isWeaklySaturated S _
  have : W.RespectsIso := inferInstance
  obtain ⟨K, _, hK⟩ := exists_boundedMorphismPropertyRepresentatives κ W
  have hle : weakSaturation.{w} K ≤ W :=
    weakSaturation_le (fun _ _ f hf ↦ ((hK f).mp (K.le_isoClosure f hf)).2.2)
  refine ⟨K, inferInstance, hle, hK, fun F H f hF hH ↦ ⟨hle f, fun hf ↦ ?_⟩⟩
  obtain ⟨_, _, g, hg, ⟨e⟩⟩ := (hK f).mpr ⟨hF, hH, hf⟩
  exact ((weakSaturation.{w} K).arrow_mk_iso_iff e).mp (le_weakSaturation K _ hg)

/-- To prove that the bounded generators generate all componentwise maps, it suffices
to upgrade right lifting against the generators to right lifting against the entire
componentwise class. Both tests are in the actual enriched diagram category. -/
theorem weakSaturation_eq_componentwise_iff_rlp (S : EnrichedCotensors V A)
    [HasColimitsOfSize.{w, w} A] [IsLocallyPresentable.{w} D]
    (G : MorphismProperty A) (K : MorphismProperty D) [IsSmall.{w} K]
    (hK : K ≤ componentwise (weakSaturation.{w} G)) :
    weakSaturation.{w} K = componentwise (weakSaturation.{w} G) ↔
      K.rlp ≤ (componentwise (weakSaturation.{w} G)).rlp := by
  constructor
  · intro h
    rw [← h, rlp_weakSaturation]
  · intro h
    let := componentwise_isWeaklySaturated (C := C) S (weakSaturation.{w} G)
    refine le_antisymm (weakSaturation_le hK) ?_
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable K]
    exact (le_llp_rlp _).trans (antitone_llp h)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma A.3.3.3. Pointwise membership in the target weak saturation
is generated by a small family in the original enriched diagram category. -/
theorem exists_enrichedDiagramWeakSaturationGenerators [IsLocallyPresentable.{w} A]
    (T : EnrichedTensors V A) (S : EnrichedCotensors V A) (I : MorphismProperty A) [IsSmall.{w} I] :
    ∃ (K : MorphismProperty D) (_ : IsSmall.{w} K),
      weakSaturation.{w} K = componentwise (weakSaturation.{w} I) := by
  let J := Shrink.{w} I.toSet
  let e := equivShrink I.toSet
  let endpoints : J ⊕ J → A :=
    Sum.elim (fun j ↦ (e.symm j).1.left) (fun j ↦ (e.symm j).1.right)
  obtain ⟨κ, _, hκ, hC, _, hEnds, _⟩ := exists_enrichedPresentabilityRank C T endpoints S
  let : IsCardinalLocallyPresentable D κ := isCardinalLocallyPresentable C T κ S
  let : IsLocallyPresentable.{w} D := ⟨κ, inferInstance, inferInstance⟩
  let W := weakSaturation.{w} I
  obtain ⟨K, _, _, hK, _⟩ := exists_boundedEnrichedDiagramGenerators (C := C) S κ T I
  have hcompact : I ≤ compactArrows W κ := fun U V g h ↦
    ⟨le_weakSaturation I g h,
      by simpa only [endpoints, Sum.elim_inl, Equiv.symm_apply_apply, Arrow.mk_left] using hEnds (.inl (e ⟨Arrow.mk g, h⟩)),
      by simpa only [endpoints, Sum.elim_inr, Equiv.symm_apply_apply, Arrow.mk_right] using hEnds (.inr (e ⟨Arrow.mk g, h⟩))⟩
  have hleft : K ≤ componentwise W := fun _ _ p hp ↦ ((hK p).mp (K.le_isoClosure p hp)).2.2
  refine ⟨K, inferInstance, (weakSaturation_eq_componentwise_iff_rlp S I K hleft).mpr ?_⟩
  intro X Y p hp F G f hf
  let P (x : C) := Classical.choice (CellTree.exists_goodCellTree_of_generators hκ I rfl hcompact (hf x))
  apply hasLiftingProperty_of_enrichedSlice_extensions (T := T) S (P := P) hκ hC p
  intro M N e hsmall
  have hs (x : C) : (compactArrows W κ).pushouts (component e.hom x) := by
    rw [GoodCellLowerSlice.Extends.component_hom]
    exact (P x).inclusion_pushout_of_smallDifference I rfl hcompact
      (M.support x).lower' (N.support x).lower' (e.le x) (hsmall x)
  obtain ⟨B, H, g, b, d, hB, hH, hg, sq⟩ :=
    exists_boundedEnrichedDiagram_pushout T S hC e.hom hs
  have hW : componentwise W g :=
    fun x ↦ (pushouts_le_iff (P := compactArrows W κ) (Q := W)).2 (fun _ _ _ h ↦ h.1) _ (hg x)
  have hKg : weakSaturation.{w} K g := by
    obtain ⟨_, _, g', hg', ⟨iso⟩⟩ := (hK g).mpr ⟨hB, hH, hW⟩
    exact ((weakSaturation.{w} K).arrow_mk_iso_iff iso).mp (le_weakSaturation K _ hg')
  have hp' : (weakSaturation.{w} K).rlp p := (rlp_weakSaturation K).symm ▸ hp
  exact hp' _ (of_isPushout sq.flip hKg)

private theorem generatedWeakFactorizationSystem [IsLocallyPresentable.{w} D]
    (I : MorphismProperty D) [IsSmall.{w} I] :
    IsWeakFactorizationSystem I.rlp.llp I.rlp := by
  let := hasFunctorialFactorization_smallObject I
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  exact .mk' _ _ (fun i p hi hp ↦ weakSaturation_le_llp_rlp I i hi p hp)

private theorem finiteLimits_of_tensors [HasFiniteLimits A] (T : EnrichedTensors V A) :
    HasFiniteLimits D where
  out J _ _ := by
    let (B : A) : (eCoyoneda V B).IsRightAdjoint := (T.tensorParameterAdjunction B).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape J V A := ⟨fun _ ↦ {}⟩
    exact hasLimitsOfShape_of_hasConicalLimits

section Projective

variable [ModelCategory A] [IsLocallyPresentable.{w} A]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)

include S in
private theorem projectiveTrivialCofibrations_eq
    [IsLocallyPresentable.{w} D] (J : MorphismProperty A) [IsSmall.{w} J]
    (hJ : J.rlp = fibrations A)
    (ht : ∀ x : C, trivialCofibrations A ≤
      (componentwise (trivialCofibrations A)).inverseImage (T.freeEvaluation x)) :
    (projectiveFibrations (V := V) (C := C) (A := A)).llp =
      projectiveCofibrations ⊓ diagramWeakEquivalences := by
  let L := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  have hL : L.rlp = projectiveFibrations := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ]
  have hObj : (projectiveFibrations (V := V) (C := C) (A := A)).llp ≤
      componentwise (trivialCofibrations A) := by
    rw [← hL, ← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    let : IsWeaklySaturated.{w} (trivialCofibrations A) := by
      rw [← fibrations_llp]
      infer_instance
    let : IsWeaklySaturated.{w} (componentwise (V := V) (C := C) (trivialCofibrations A)) :=
      componentwise_isWeaklySaturated S _
    apply weakSaturation_le
    rintro _ _ _ ⟨⟨x, j⟩⟩
    apply ht x
    rw [← fibrations_llp, ← hJ]
    exact le_llp_rlp J _ j.prop
  apply le_antisymm
  · exact le_inf (antitone_llp inf_le_left) (fun _ _ f hf x ↦ (hObj f hf x).2)
  · intro X Y f hf
    let := hasFunctorialFactorization_smallObject L
    let d := factorizationData (weakSaturation.{w} L) L.rlp f
    have hi : (projectiveFibrations (V := V) (C := C) (A := A)).llp d.i :=
      hL ▸ weakSaturation_le_llp_rlp L _ d.hi
    have hp : projectiveFibrations d.p := hL ▸ d.hp
    have hiw : diagramWeakEquivalences d.i := fun x ↦ (hObj d.i hi x).2
    have hw : diagramWeakEquivalences d.p :=
      (diagramWeakEquivalences (V := V) (C := C) (A := A)).of_precomp d.i d.p
        hiw (by rw [d.fac]; exact hf.2)
    have : HasLiftingProperty f d.p := hf.1 _ ⟨hp, hw⟩
    exact (projectiveFibrations (V := V) (C := C) (A := A)).llp.of_retract
      (RetractArrow.ofLeftLiftingProperty d.fac) hi

include S in
/- The assembly uses the two small families of free diagram maps. -/
private theorem exists_projectiveEnrichedDiagramModel_of_preservation
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    (ht : ∀ x : C, trivialCofibrations A ≤
      (componentwise (trivialCofibrations A)).inverseImage (T.freeEvaluation x)) :
    ∃ M : ModelCategory D, letI := M
      IsLocallyPresentable.{w} D ∧
      cofibrations D = projectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = projectiveFibrations ∧
      cofibrations D = weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I) ∧
      trivialCofibrations D =
        weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J) := by
  let : IsLocallyPresentable.{w} D := isLocallyPresentable C T S
  let : HasFiniteLimits D := finiteLimits_of_tensors T
  let K := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I
  let L := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J
  let : CategoryWithCofibrations D := ⟨projectiveCofibrations⟩
  let : CategoryWithWeakEquivalences D := ⟨diagramWeakEquivalences⟩
  let : CategoryWithFibrations D := ⟨projectiveFibrations⟩
  have hK : K.rlp = trivialFibrations D := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hI]
    exact componentwise_inf _ _
  have hL : L.rlp = fibrations D := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hJ]
    rfl
  have hKL : K.rlp.llp = cofibrations D := hK ▸ rfl
  have hLL : L.rlp.llp = trivialCofibrations D := by
    rw [hL]
    exact projectiveTrivialCofibrations_eq T S J hJ ht
  let : IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D) :=
    hKL ▸ hK ▸ generatedWeakFactorizationSystem K
  let : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) :=
    hLL ▸ hL ▸ generatedWeakFactorizationSystem L
  let : (weakEquivalences D).HasTwoOutOfThreeProperty :=
    inferInstanceAs (diagramWeakEquivalences (V := V) (C := C) (A := A)).HasTwoOutOfThreeProperty
  exact ⟨ModelCategory.mk' D, inferInstance, rfl, rfl, rfl,
    hKL.symm.trans (weakSaturation_eq_llp_rlp_of_isLocallyPresentable K).symm,
    hLL.symm.trans (weakSaturation_eq_llp_rlp_of_isLocallyPresentable L).symm⟩

include S in
/-- The projective part of HTT Proposition A.3.3.2. Excellence supplies
cofibrancy of each enriching object, and the tensor pushout-product axiom
supplies the componentwise trivial cofibrations used in the construction. -/
theorem exists_projectiveEnrichedDiagramModel [ModelCategory V]
    (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ M : ModelCategory D, letI := M
      IsLocallyPresentable.{w} D ∧
      cofibrations D = projectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = projectiveFibrations ∧
      cofibrations D = weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I) ∧
      trivialCofibrations D =
        weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J) := by
  apply exists_projectiveEnrichedDiagramModel_of_preservation T S I J hI hJ
  intro x U W f hf y
  rw [T.freeEvaluation_map_component]
  let := hV (x ⟶[V] y)
  have h := T.tensorCoefficient_model hT (x ⟶[V] y) f hf.1
  exact ⟨h.1, h.2 hf.2⟩

end Projective

section Injective

variable [ModelCategory A] [IsLocallyPresentable.{w} A] [ModelCategory V]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  (hV : ∀ K : V, IsCofibrant K) (hT : T.IsModelCompatible)

include T S hV hT in
/-- The injective assembly from small generators for the two pointwise left classes.
HTT Lemma A.3.3.3 is used to supply these two families. -/
theorem exists_injectiveEnrichedDiagramModelOfGenerators
    (I J : MorphismProperty D) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : weakSaturation.{w} I = componentwise (cofibrations A))
    (hJ : weakSaturation.{w} J = componentwise (trivialCofibrations A)) :
    ∃ M : ModelCategory D, letI := M
      IsLocallyPresentable.{w} D ∧
      cofibrations D = injectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = injectiveFibrations ∧
      cofibrations D = weakSaturation.{w} I ∧
      trivialCofibrations D = weakSaturation.{w} J := by
  let : IsLocallyPresentable.{w} D := isLocallyPresentable C T S
  let : HasFiniteLimits D := finiteLimits_of_tensors T
  let : CategoryWithCofibrations D := ⟨injectiveCofibrations⟩
  let : CategoryWithWeakEquivalences D := ⟨diagramWeakEquivalences⟩
  let : CategoryWithFibrations D := ⟨injectiveFibrations⟩
  let : (weakEquivalences D).HasTwoOutOfThreeProperty :=
    inferInstanceAs (diagramWeakEquivalences (V := V) (C := C) (A := A)).HasTwoOutOfThreeProperty
  have hI' : weakSaturation.{w} I = cofibrations D := hI
  have hJ' : weakSaturation.{w} J = trivialCofibrations D :=
    hJ.trans (componentwise_inf _ _)
  have hJR : J.rlp = fibrations D := by
    rw [← rlp_weakSaturation, hJ']
    rfl
  have hIR : I.rlp = (cofibrations D).rlp := by rw [← rlp_weakSaturation, hI]; rfl
  have hObj : (cofibrations D).rlp ≤ componentwise (trivialFibrations A) := by
    rw [← cofibrations_rlp]
    apply componentwise_rlp_le (fun x : C ↦ T.freeEvaluation x)
      (fun x ↦ T.freeEvaluationAdjunction x)
    intro x X Y i hi y
    rw [T.freeEvaluation_map_component]
    let := hV (x ⟶[V] y)
    exact (T.tensorCoefficient_model hT (x ⟶[V] y) i hi).1
  have hR : (cofibrations D).rlp = trivialFibrations D := by
    apply le_antisymm
    · exact le_inf (antitone_rlp inf_le_left) (fun _ _ p hp x ↦ (hObj p hp x).2)
    · intro X Y p hp
      let := hasFunctorialFactorization_smallObject I
      let d := factorizationData (weakSaturation.{w} I) I.rlp p
      have hr : (cofibrations D).rlp d.p := hIR ▸ d.hp
      have hw : weakEquivalences D d.p := fun x ↦ (hObj d.p hr x).2
      have hi : weakEquivalences D d.i :=
        (weakEquivalences D).of_postcomp d.i d.p hw (by rw [d.fac]; exact hp.2)
      have hc : cofibrations D d.i := hI' ▸ d.hi
      have : HasLiftingProperty d.i p := hp.1 _ ⟨hc, hi⟩
      exact (cofibrations D).rlp.of_retract (RetractArrow.ofRightLiftingProperty d.fac) hr
  let : IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D) := by
    rw [← hR, ← hIR]
    rw [← hI', weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    exact generatedWeakFactorizationSystem I
  let : IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D) := by
    rw [← hJR, ← hJ', weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
    exact generatedWeakFactorizationSystem J
  exact ⟨ModelCategory.mk' D, inferInstance, rfl, rfl, rfl, hI.symm, hJ'.symm⟩

include T S hV hT in
/-- The injective part of HTT Proposition A.3.3.2, with small generators for
both left classes. -/
theorem exists_injectiveEnrichedDiagramModel
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ (M : ModelCategory D) (K L : MorphismProperty D) (_ : IsSmall.{w} K) (_ : IsSmall.{w} L),
      letI := M
      IsLocallyPresentable.{w} D ∧
      cofibrations D = injectiveCofibrations ∧
      weakEquivalences D = diagramWeakEquivalences ∧
      fibrations D = injectiveFibrations ∧
      cofibrations D = weakSaturation.{w} K ∧
      trivialCofibrations D = weakSaturation.{w} L := by
  obtain ⟨K, _, hK⟩ := exists_enrichedDiagramWeakSaturationGenerators (C := C) T S I
  obtain ⟨L, _, hL⟩ := exists_enrichedDiagramWeakSaturationGenerators (C := C) T S J
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable I, hI, trivialFibrations_llp] at hK
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable J, hJ, fibrations_llp] at hL
  obtain ⟨M, hM⟩ := exists_injectiveEnrichedDiagramModelOfGenerators T S hV hT K L hK hL
  exact ⟨M, K, L, inferInstance, inferInstance, hM⟩

include T S hV hT in
/-- HTT Proposition A.3.3.2. The two combinatorial model structures use the
same original enriched diagrams and transformations, with the stated
projective and injective classes. -/
theorem exists_enrichedDiagramModelStructures
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    ∃ (P M : ModelCategory D) (K L : MorphismProperty D) (_ : IsSmall.{w} K) (_ : IsSmall.{w} L),
      IsLocallyPresentable.{w} D ∧
      (letI := P
       cofibrations D = projectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = projectiveFibrations ∧
       cofibrations D = weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I) ∧
       trivialCofibrations D =
         weakSaturation.{w} (evaluationGenerators (fun x : C ↦ T.freeEvaluation x) J)) ∧
      (letI := M
       cofibrations D = injectiveCofibrations ∧
       weakEquivalences D = diagramWeakEquivalences ∧
       fibrations D = injectiveFibrations ∧
       cofibrations D = weakSaturation.{w} K ∧
       trivialCofibrations D = weakSaturation.{w} L) := by
  obtain ⟨P, hD, hP⟩ := exists_projectiveEnrichedDiagramModel (C := C) T S hV hT I J hI hJ
  obtain ⟨M, K, L, hK, hL, _, hM⟩ := exists_injectiveEnrichedDiagramModel (C := C) T S hV hT I J hI hJ
  exact ⟨P, M, K, L, hK, hL, hD, hP, hM⟩

end Injective

end HigherToposTheory.EnrichedFunctorCategory
