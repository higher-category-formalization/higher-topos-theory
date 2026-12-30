module

public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter1.EnrichedPresheafEmbedding
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter4.CoherentDiagramStrictification

import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.ProjectiveDiagramModel

/-!
# Fully faithful enriched Yoneda embedding into a simplicial model category (HTT Remark 1.2.6.2)

Advances [HTT Remark 1.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56)
(April 9, 2017 IAS edition, printed p. 38 / PDF p. 56; Hub `#4148`), connecting the
all-degree enriched Yoneda isomorphism of `HigherToposTheory.Chapter1.EnrichedPresheafEmbedding`
(Hub `#3804`) with the enriched diagram simplicial model structures of
`HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility` (HTT Remark A.3.3.4) and
the coherent-diagram straightening of `HigherToposTheory.Chapter4.CoherentDiagramStrictification`
(HTT Corollary 4.2.4.7):

1. **Combinatorial simplicial model category on `SimplicialPresheafCategory B`**:
   - For any small simplicial category `B : SmallSimplicialCategory.{u}`,
     `exists_simplicialModelCategory_simplicialPresheafCategory` equips
     `SimplicialPresheafCategory B` (`EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}` with the
     self-enrichment `MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}`) with both the
     projective and injective combinatorial simplicial model structures
     (`IsLocallyPresentable.{u}`, `IsEnrichedModelCategory SSet.{u}`, and
     `IsSimplicialModelCategory.{u}`).
2. **Fully faithful enriched Yoneda embedding into a simplicial model category**:
   - `enrichedYonedaEmbedding B : EnrichedFunctor SSet.{u} B (SimplicialPresheafCategory B)`
     sends `a ↦ representablePresheaf B a` (`enrichedYonedaEmbedding_obj`) and maps hom
     simplicial sets by the all-degree isomorphism `(representableDiagramEnrichedHomIso B a b).inv`
     (`isIso_enrichedYonedaEmbedding_map`, hence `isFullyFaithful_enrichedYonedaEmbedding` in the
     sense of `SimplicialFunctor.IsFullyFaithful`).
   - `isCofibrant_enrichedYonedaEmbedding_of_projective` proves every representable is
     projectively cofibrant; `isFibrant_enrichedYonedaEmbedding_iff_of_projective` proves a
     representable is projectively fibrant (hence bifibrant) if and only if every incoming hom
     simplicial set `x ⟶[SSet.{u}] a` is a Kan complex; `isCofibrant_enrichedYonedaEmbedding_of_injective`
     proves every representable is injectively cofibrant.
   - `exists_fullyFaithful_simplicialModelEmbedding` packages the full enriched Yoneda embedding
     of `B` into a combinatorial simplicial model category (landing in bifibrant objects when
     `B` is locally Kan).
3. **Coherent-diagram straightening after equivalent replacement (Corollary 4.2.4.7 link)**:
   - `exists_simplicialModelEmbedding_and_strictCoherentDiagram` combines the bifibrant
     simplicial-model-category embedding of a locally Kan `B` with straightening of any
     homotopy coherent diagram `N(I) ⟶ N(B)` after replacing `B` by a categorically equivalent
     locally Kan simplicial category.

Scope boundary: the remark's sentence asserting that every homotopy coherent diagram in a
fixed simplicial model category `A°` is already equivalent to a strict diagram without
replacing the target (citing HTT Proposition 4.2.4.4, which is refuted for arbitrary chunks
in Hub `#3400` and still open for the full bifibrant subcategory `A°`) is not formalized here;
ledger row `1.2.6.2` accordingly stays `planned`.
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedPresheafEmbedding
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedPresheafEmbeddingComplete

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

/-- The enriched category of simplicial presheaves `EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}`
(with the canonical internal-hom self-enrichment on `SSet.{u}`) and enriched hom objects given by
the literal Book end `diagramEnrichedHom`. -/
abbrev SimplicialPresheafCategory (B : SmallSimplicialCategory.{u}) : Type (u + 1) :=
  EnrichedFunctorCategory SSet.{u} Bᵒᵖ SSet.{u}

/-- The simplicially enriched Yoneda embedding of any small simplicial category `B` into
`SimplicialPresheafCategory B`, using the mounted `representablePresheaf` and
all-degree Yoneda isomorphism `representableDiagramEnrichedHomIso`. -/
@[expose] def enrichedYonedaEmbedding (B : SmallSimplicialCategory.{u}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    EnrichedFunctor SSet.{u} B (SimplicialPresheafCategory B) :=
  letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  { obj := fun a ↦ EnrichedFunctorCategory.of (representablePresheaf B a)
    map := fun a b ↦ (representableDiagramEnrichedHomIso B a b).inv
    map_id := fun a ↦ by
      apply EnrichedPresheafEmbedding.diagramEnrichedHom_ext
      intro x
      erw [representableDiagramEnrichedHomIso_inv_id, diagramEnrichedId_projection, diagram_eId_π]
      rfl
    map_comp := fun a b c ↦ by
      apply EnrichedPresheafEmbedding.diagramEnrichedHom_ext
      intro x
      erw [representableDiagramEnrichedHomIso_inv_comp, Category.assoc,
        diagramEnrichedComp_projection, Category.assoc, diagram_eComp_π]
      rfl }

/-- All-degree full faithfulness of `enrichedYonedaEmbedding B`: every induced morphism on
enriched hom simplicial sets is an isomorphism in `SSet.{u}`. -/
theorem isIso_enrichedYonedaEmbedding_map (B : SmallSimplicialCategory.{u}) (a b : B) :
    IsIso ((enrichedYonedaEmbedding B).map a b) :=
  inferInstanceAs (IsIso (representableDiagramEnrichedHomIso B a b).inv)

/-- Homotopical full faithfulness of `enrichedYonedaEmbedding B` in the sense of HTT
Definition 1.2.10.1 (`SimplicialFunctor.IsFullyFaithful`), following immediately from its
all-degree hom isomorphisms. -/
theorem isFullyFaithful_enrichedYonedaEmbedding (B : SmallSimplicialCategory.{u}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    SimplicialFunctor.IsFullyFaithful (enrichedYonedaEmbedding B) := fun a b ↦ by
  let := isIso_enrichedYonedaEmbedding_map B a b
  exact Functor.map_isIso _ _

/-- The object image of `enrichedYonedaEmbedding B` is `representablePresheaf B a`. -/
@[simp]
theorem enrichedYonedaEmbedding_obj (B : SmallSimplicialCategory.{u}) (a : B) :
    (enrichedYonedaEmbedding B).obj a = EnrichedFunctorCategory.of (representablePresheaf B a) :=
  rfl

/-- The hom map of `enrichedYonedaEmbedding B` is literally
`(representableDiagramEnrichedHomIso B a b).inv`. -/
@[simp]
theorem enrichedYonedaEmbedding_map (B : SmallSimplicialCategory.{u}) (a b : B) :
    (enrichedYonedaEmbedding B).map a b = (representableDiagramEnrichedHomIso B a b).inv :=
  rfl

/-- Component evaluation of an enriched Yoneda map at `x : B`. -/
@[simp]
theorem enrichedYonedaEmbedding_map_projection (B : SmallSimplicialCategory.{u}) (a b x : B) :
    (enrichedYonedaEmbedding B).map a b ≫
        diagramEnrichedHomProjection (representablePresheaf B a) (representablePresheaf B b)
          (op x) =
      MonoidalClosed.curry (eComp SSet.{u} x a b) :=
  representableDiagramEnrichedHomIso_inv_projection B a b x

private theorem ev_curry_unit_app {A Y : SSet.{u}} (φ : A ⊗ 𝟙_ SSet.{u} ⟶ Y)
    {d : SimplexCategoryᵒᵖ} (x : A.obj d) :
    ((ihom.ev A).app Y).app d ⟨x, (MonoidalClosed.curry φ).app d PUnit.unit⟩ =
      φ.app d ⟨x, PUnit.unit⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y φ) d)
    ⟨x, PUnit.unit⟩

private def fromRepresentablePointHom (B : SmallSimplicialCategory.{u}) (a : B)
    (F : SimplicialPresheafCategory B) (s : 𝟙_ SSet.{u} ⟶ F.toEnrichedFunctor.obj (op a)) :
    (enrichedYonedaEmbedding B).obj a ⟶ F :=
  (ordinaryHomEquiv ((enrichedYonedaEmbedding B).obj a) F).symm
    ((diagramEnrichedHomEquiv (representablePresheaf B a) F.toEnrichedFunctor (𝟙_ SSet.{u})).symm
      { app := fun x ↦
          MonoidalClosed.curry
            ((ρ_ (x.unop ⟶[SSet.{u}] a)).hom ≫
              (SimplicialPresheaf.Transformation.mapValue
                (fromRepresentablePoint ⟨F.toEnrichedFunctor⟩ s) x.unop))
        naturality := fun x y ↦ by
          let FP : SimplicialPresheaf B := F.toEnrichedFunctor
          let φ (z : Bᵒᵖ) : (z.unop ⟶[SSet.{u}] a) ⊗ 𝟙_ SSet.{u} ⟶ FP.obj z :=
            (ρ_ (z.unop ⟶[SSet.{u}] a)).hom ≫
              SimplicialPresheaf.Transformation.mapValue
                (fromRepresentablePoint ⟨FP⟩ s) z.unop
          have h := (SimplicialPresheaf.Transformation.action_naturality
            (fromRepresentablePoint ⟨FP⟩ s) y.unop x.unop)
          apply MonoidalClosed.uncurry_injective
          simp only [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.uncurry_natural_left,
            MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose]
          apply NatTrans.ext
          funext d
          apply ConcreteCategory.hom_ext
          rintro ⟨v, ⟨⟩, g⟩
          have hv := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
            (NatTrans.congr_app h d) (g, v)
          change ((ihom.ev ((y.unop ⟶[SSet.{u}] a) : SSet.{u})).app (FP.obj y)).app d
              ⟨((representablePresheaf B a).action y.unop x.unop).app d (g, v),
                (MonoidalClosed.curry (φ y)).app d PUnit.unit⟩ =
            (SimplicialPresheaf.action FP y.unop x.unop).app d
              (g, ((ihom.ev ((x.unop ⟶[SSet.{u}] a) : SSet.{u})).app (FP.obj x)).app d
                ⟨v, (MonoidalClosed.curry (φ x)).app d PUnit.unit⟩)
          rw [ev_curry_unit_app (φ y), ev_curry_unit_app (φ x)]
          exact hv })

private theorem component_fromRepresentablePointHom (B : SmallSimplicialCategory.{u}) (a : B)
    (F : SimplicialPresheafCategory B) (s : 𝟙_ SSet.{u} ⟶ F.toEnrichedFunctor.obj (op a))
    (x : Bᵒᵖ) :
    EnrichedFunctorCategory.component (fromRepresentablePointHom B a F s) x =
      SimplicialPresheaf.Transformation.mapValue
        (fromRepresentablePoint ⟨F.toEnrichedFunctor⟩ s) x.unop := by
  have hp := diagram_eHomEquiv_π (fromRepresentablePointHom B a F s) x
  unfold fromRepresentablePointHom at hp
  rw [show eHomEquiv SSet.{u} ((ordinaryHomEquiv _ _).symm _) = _ from
    Equiv.apply_symm_apply (ordinaryHomEquiv _ _) _] at hp
  have hp' := (diagramEnrichedHomEquiv_symm_projection _ x).symm.trans hp
  apply (eHomEquiv SSet.{u}).injective
  erw [← hp']
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  rfl

/-- Degree-zero Yoneda bijection in `SimplicialPresheafCategory B`: morphisms from the
representable presheaf `(enrichedYonedaEmbedding B).obj a` to any `F` correspond bijectively
to global points `𝟙_ SSet.{u} ⟶ F(a)`. -/
def enrichedYonedaHomEquiv (B : SmallSimplicialCategory.{u}) (a : B)
    (F : SimplicialPresheafCategory B) :
    ((enrichedYonedaEmbedding B).obj a ⟶ F) ≃
      (𝟙_ SSet.{u} ⟶ F.toEnrichedFunctor.obj (op a)) where
  toFun f :=
    eId SSet.{u} a ≫ EnrichedFunctorCategory.component f (op a)
  invFun s := fromRepresentablePointHom B a F s
  left_inv f := by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro k
    change (EnrichedFunctorCategory.component (fromRepresentablePointHom B a F _) x).app d k = _
    rw [component_fromRepresentablePointHom]
    change (SimplicialPresheaf.Transformation.mapValue
        (fromRepresentablePoint ⟨F.toEnrichedFunctor⟩
          (eId SSet.{u} a ≫ EnrichedFunctorCategory.component f (op a))) x.unop).app d k = _
    rw [fromRepresentablePoint_component_app]
    let FP : SimplicialPresheaf B := F.toEnrichedFunctor
    have hnat := EnrichedFunctorCategory.component_naturality f (op a) x
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight] at hnat
    have hnat' : MonoidalClosed.uncurry ((representablePresheaf B a).map (op a) x) ≫
          EnrichedFunctorCategory.component f x =
        (EnrichedFunctorCategory.component f (op a) ▷ (x.unop ⟶[SSet.{u}] a)) ≫
          MonoidalClosed.uncurry (FP.map (op a) x) := by
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
      erw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry]
      exact hnat
    have hpt := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app hnat' d) ((eId SSet.{u} a).app d PUnit.unit, k)
    have hAct : (SimplicialPresheaf.action FP x.unop a).app d
        (k, (EnrichedFunctorCategory.component f (op a)).app d ((eId SSet.{u} a).app d PUnit.unit)) =
        (EnrichedFunctorCategory.component f x).app d
          ((eComp SSet.{u} x.unop a a).app d (k, (eId SSet.{u} a).app d PUnit.unit)) := by
      have hrep := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (NatTrans.congr_app (representablePresheaf_action B a x.unop a) d)
        (k, (eId SSet.{u} a).app d PUnit.unit)
      exact hpt.symm.trans (congrArg ((EnrichedFunctorCategory.component f x).app d) hrep)
    have hId : (eComp SSet.{u} x.unop a a).app d (k, (eId SSet.{u} a).app d PUnit.unit) = k :=
      ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (NatTrans.congr_app (e_comp_id SSet.{u} x.unop a) d) k
    change (SimplicialPresheaf.action FP x.unop a).app d
        (k, (EnrichedFunctorCategory.component f (op a)).app d ((eId SSet.{u} a).app d PUnit.unit)) = _
    rw [hAct, hId]
  right_inv s := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro ⟨⟩
    change (EnrichedFunctorCategory.component (fromRepresentablePointHom B a F s) (op a)).app d
      ((eId SSet.{u} a).app d PUnit.unit) = _
    rw [component_fromRepresentablePointHom]
    change (SimplicialPresheaf.Transformation.mapValue
        (fromRepresentablePoint ⟨F.toEnrichedFunctor⟩ s) a).app d ((eId SSet.{u} a).app d PUnit.unit) = _
    rw [fromRepresentablePoint_component_app]
    let FP : SimplicialPresheaf B := F.toEnrichedFunctor
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (SimplicialPresheaf.action_id FP a) d) (s.app d PUnit.unit)

/-- Naturality of `enrichedYonedaHomEquiv` in the target `F`. -/
theorem enrichedYonedaHomEquiv_comp (B : SmallSimplicialCategory.{u}) (a : B)
    {E F : SimplicialPresheafCategory B} (f : (enrichedYonedaEmbedding B).obj a ⟶ E)
    (p : E ⟶ F) :
    enrichedYonedaHomEquiv B a F (f ≫ p) =
      enrichedYonedaHomEquiv B a E f ≫ EnrichedFunctorCategory.component p (op a) := by
  simp only [enrichedYonedaHomEquiv, Equiv.coe_fn_mk, EnrichedFunctorCategory.component_comp,
    Category.assoc]

/-- The unique map from any initial object `Z` to `(enrichedYonedaEmbedding B).obj a` is a
projective cofibration in `SimplicialPresheafCategory B` (with respect to `kanQuillenModelCategory`). -/
theorem projectiveCofibrations_initial_to_enrichedYonedaEmbedding
    (B : SmallSimplicialCategory.{u}) (a : B)
    {Z : SimplicialPresheafCategory B} (hZ : IsInitial Z) :
    letI := kanQuillenModelCategory.{u}
    EnrichedFunctorCategory.projectiveCofibrations (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u})
      (hZ.to ((enrichedYonedaEmbedding B).obj a)) := by
  let := kanQuillenModelCategory.{u}
  intro E F p hp
  refine ⟨fun {f g} _ ↦ ?_⟩
  have htriv : trivialFibrations SSet.{u} (EnrichedFunctorCategory.component p (op a)) :=
    ⟨hp.1 (op a), hp.2 (op a)⟩
  let t : ⊥_ SSet.{u} ⟶ 𝟙_ SSet.{u} := initial.to _
  have ht : cofibrations SSet.{u} t := by
    have hMono : Mono t :=
      ⟨fun {_} g₁ _ _ ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        ((initial.to ((Functor.const _).obj PEmpty.{u + 1}) :
          ⊥_ SSet.{u} ⟶ (Functor.const _).obj PEmpty.{u + 1}).app d (g₁.app d x)).elim⟩
    exact (cofibration_iff t).1 ((SSet.modelCategoryQuillen.cofibration_iff t).2 hMono)
  have hlift : HasLiftingProperty t (EnrichedFunctorCategory.component p (op a)) :=
    hasLiftingProperty_of_wfs (W₁ := cofibrations SSet.{u}) (W₂ := trivialFibrations SSet.{u})
      t (EnrichedFunctorCategory.component p (op a)) ht htriv
  let sq : CommSq (initial.to (E.toEnrichedFunctor.obj (op a))) t
      (EnrichedFunctorCategory.component p (op a)) (enrichedYonedaHomEquiv B a F g) :=
    ⟨initial.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨(enrichedYonedaHomEquiv B a E).symm sq.lift, hZ.hom_ext _ _, ?_⟩
  apply (enrichedYonedaHomEquiv B a F).injective
  rw [enrichedYonedaHomEquiv_comp, Equiv.apply_symm_apply]
  exact sq.fac_right

/-- **Projective and injective combinatorial simplicial model structures on
`SimplicialPresheafCategory B`** (instantiating HTT Remark A.3.3.4 on `SSet.{u}` with the
Kan–Quillen model structure). -/
theorem exists_simplicialModelCategory_simplicialPresheafCategory
    (B : SmallSimplicialCategory.{u}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    letI := kanQuillenModelCategory.{u}
    haveI := kanQuillen_isMonoidalModelCategory.{u}
    let D := SimplicialPresheafCategory B
    let T := selfEnrichedTensors SSet.{u}
    ∃ (P M : ModelCategory D) (K L : MorphismProperty D) (_ : IsSmall.{u} K) (_ : IsSmall.{u} L),
      IsLocallyPresentable.{u} D ∧
      (letI := P
       cofibrations D = EnrichedFunctorCategory.projectiveCofibrations ∧
       weakEquivalences D = EnrichedFunctorCategory.diagramWeakEquivalences ∧
       fibrations D = EnrichedFunctorCategory.projectiveFibrations ∧
       cofibrations D =
         weakSaturation.{u}
           (evaluationGenerators (fun x : Bᵒᵖ ↦ T.freeEvaluation x) SSet.modelCategoryQuillen.I) ∧
       trivialCofibrations D =
         weakSaturation.{u}
           (evaluationGenerators (fun x : Bᵒᵖ ↦ T.freeEvaluation x) SSet.modelCategoryQuillen.J) ∧
       IsEnrichedModelCategory SSet.{u} D ∧
       IsSimplicialModelCategory.{u} D) ∧
      (letI := M
       cofibrations D = EnrichedFunctorCategory.injectiveCofibrations ∧
       weakEquivalences D = EnrichedFunctorCategory.diagramWeakEquivalences ∧
       fibrations D = EnrichedFunctorCategory.injectiveFibrations ∧
       cofibrations D = weakSaturation.{u} K ∧
       trivialCofibrations D = weakSaturation.{u} L ∧
       IsEnrichedModelCategory SSet.{u} D ∧
       IsSimplicialModelCategory.{u} D) := by
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  obtain ⟨hLPSSet, hSmallI, hSmallJ, _, _⟩ := KanModelStructure.combinatorial.{u}
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff_of_isInitial (initial.to K) initialIsInitial,
      SSet.modelCategoryQuillen.cofibration_iff]
    exact ⟨fun {_} g₁ _ _ ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ((initial.to ((Functor.const _).obj PEmpty.{u + 1}) :
        ⊥_ SSet.{u} ⟶ (Functor.const _).obj PEmpty.{u + 1}).app d (g₁.app d x)).elim⟩
  let T := selfEnrichedTensors SSet.{u}
  let S := selfEnrichedCotensors kanQuillen_isMonoidalModelCategory.{u}.tensorRight_isLeftAdjoint
  have hT : T.IsModelCompatible :=
    (T.isLeftQuillenBifunctor_iff S).1 ((isEnrichedModelCategory_self (S := SSet.{u})).tensor T)
  have hI : SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
    rw [← rlp_monomorphisms]
    ext X Y f
    constructor
    · intro h
      let : Fibration f := (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
      exact (mem_trivialFibrations_iff f).2 ⟨inferInstance, (weakEquivalence_iff f).2
        ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 h)⟩
    · intro h
      obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff f).1 h
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2
        ((weakEquivalence_iff f).1 hw)
  have hJ : SSet.modelCategoryQuillen.J.{u}.rlp = fibrations SSet.{u} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  obtain ⟨P, M, K, L, hK, hL, hD, hP, hM⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := Bᵒᵖ) (A := SSet.{u})
      T S hV hT SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI hJ
  refine ⟨P, M, K, L, hK, hL, hD, ?_, ?_⟩
  · let := P
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hP.2.2.2.2.2⟩
  · let := M
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2,
      isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hM.2.2.2.2.2⟩

/-- In the projective simplicial model structure on `SimplicialPresheafCategory B`, every
representable presheaf `(enrichedYonedaEmbedding B).obj a` is cofibrant. -/
theorem isCofibrant_enrichedYonedaEmbedding_of_projective
    (B : SmallSimplicialCategory.{u}) [ModelCategory (SimplicialPresheafCategory B)]
    (hC : letI := kanQuillenModelCategory.{u}
      cofibrations (SimplicialPresheafCategory B) =
        EnrichedFunctorCategory.projectiveCofibrations) (a : B) :
    IsCofibrant ((enrichedYonedaEmbedding B).obj a) := by
  rw [isCofibrant_iff_of_isInitial (initialIsInitial.to _) initialIsInitial, cofibration_iff, hC]
  exact projectiveCofibrations_initial_to_enrichedYonedaEmbedding B a initialIsInitial

/-- In the projective simplicial model structure on `SimplicialPresheafCategory B`, the
representable presheaf `(enrichedYonedaEmbedding B).obj a` is fibrant if and only if every
incoming hom simplicial set `x ⟶[SSet.{u}] a` is a Kan complex. -/
theorem isFibrant_enrichedYonedaEmbedding_iff_of_projective
    (B : SmallSimplicialCategory.{u}) [ModelCategory (SimplicialPresheafCategory B)]
    (hF : letI := kanQuillenModelCategory.{u}
      fibrations (SimplicialPresheafCategory B) =
        EnrichedFunctorCategory.projectiveFibrations) (a : B) :
    IsFibrant ((enrichedYonedaEmbedding B).obj a) ↔
      ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex := by
  let T := selfEnrichedTensors SSet.{u}
  let (Y : SSet.{u}) : (eCoyoneda SSet.{u} Y).IsRightAdjoint :=
    (T.tensorParameterAdjunction Y).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{u} SSet.{u} := ⟨fun _ ↦ {}⟩
  rw [isFibrant_iff_of_isTerminal (terminal.from _) terminalIsTerminal, fibration_iff, hF]
  constructor
  · intro hf x
    let := kanQuillenModelCategory.{u}
    let : PreservesLimitsOfShape (Discrete PEmpty.{1})
        (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) (op x)) :=
      evaluation_preservesLimitsOfShape (op x)
    have hfx : Fibration (EnrichedFunctorCategory.component
        (terminal.from ((enrichedYonedaEmbedding B).obj a)) (op x)) :=
      (fibration_iff _).2 (hf (op x))
    have hl := isLimitOfPreserves
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) (op x))
      terminalIsTerminal
    have hTerm : IsTerminal ((⊤_ (SimplicialPresheafCategory B)).toEnrichedFunctor.obj (op x)) :=
      IsTerminal.ofUniqueHom
        (fun Z ↦ hl.lift ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩)
        (fun Z m ↦ hl.uniq ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩ m (fun j ↦ j.as.elim))
    have hFib : IsFibrant ((x ⟶[SSet.{u}] a) : SSet.{u}) :=
      (isFibrant_iff_of_isTerminal _ hTerm).2 hfx
    exact (kanQuillen_isFibrant_iff_kanComplex _).1 hFib
  · intro hKan x
    let := kanQuillenModelCategory.{u}
    let : PreservesLimitsOfShape (Discrete PEmpty.{1})
        (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) x) :=
      evaluation_preservesLimitsOfShape x
    have hl := isLimitOfPreserves
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) x)
      terminalIsTerminal
    have hTerm : IsTerminal ((⊤_ (SimplicialPresheafCategory B)).toEnrichedFunctor.obj x) :=
      IsTerminal.ofUniqueHom
        (fun Z ↦ hl.lift ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩)
        (fun Z m ↦ hl.uniq ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩ m (fun j ↦ j.as.elim))
    have hFib : IsFibrant ((x.unop ⟶[SSet.{u}] a) : SSet.{u}) :=
      (kanQuillen_isFibrant_iff_kanComplex _).2 (hKan x.unop)
    exact (fibration_iff _).1 ((isFibrant_iff_of_isTerminal _ hTerm).1 hFib)

/-- In the injective simplicial model structure on `SimplicialPresheafCategory B`, every
representable presheaf `(enrichedYonedaEmbedding B).obj a` is cofibrant. -/
theorem isCofibrant_enrichedYonedaEmbedding_of_injective
    (B : SmallSimplicialCategory.{u}) [ModelCategory (SimplicialPresheafCategory B)]
    (hC : letI := kanQuillenModelCategory.{u}
      cofibrations (SimplicialPresheafCategory B) =
        EnrichedFunctorCategory.injectiveCofibrations) (a : B) :
    IsCofibrant ((enrichedYonedaEmbedding B).obj a) := by
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  let S := selfEnrichedCotensors kanQuillen_isMonoidalModelCategory.{u}.tensorRight_isLeftAdjoint
  let (Y : SSet.{u}) : ((eHomFunctor SSet.{u} SSet.{u}).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  rw [isCofibrant_iff_of_isInitial (initial.to _) initialIsInitial, cofibration_iff, hC]
  intro x
  let : PreservesColimitsOfShape (Discrete PEmpty.{1})
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) x) :=
    evaluation_preservesColimitsOfShape x
  have hc := isColimitOfPreserves
    (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := SSet.{u}) x)
    initialIsInitial
  have hInit : IsInitial ((⊥_ (SimplicialPresheafCategory B)).toEnrichedFunctor.obj x) :=
    IsInitial.ofUniqueHom
      (fun Z ↦ hc.desc ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩)
      (fun Z m ↦ hc.uniq ⟨Z, ⟨fun j ↦ j.as.elim, fun {j} ↦ j.as.elim⟩⟩ m (fun j ↦ j.as.elim))
  have hMono : Mono (EnrichedFunctorCategory.component
      (initial.to ((enrichedYonedaEmbedding B).obj a)) x) :=
    ⟨fun {_} g₁ _ _ ↦ SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦
      ((hInit.to ((Functor.const _).obj PEmpty.{u + 1})).app d (g₁.app d v)).elim⟩
  exact (cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 hMono)

/-- **HTT Remark 1.2.6.2 (fully faithful embedding into a simplicial model category)**:
Every small simplicial category `B` admits a simplicially enriched Yoneda embedding
`enrichedYonedaEmbedding B : B ⟶ SimplicialPresheafCategory B` into a combinatorial simplicial
model category (witnessed by `IsLocallyPresentable.{u}`, `IsSmall.{u}` generating cofibrations
and trivial cofibrations whose weak saturations equal `cofibrations` and `trivialCofibrations`,
and `IsSimplicialModelCategory.{u}`) such that:
1. `(enrichedYonedaEmbedding B).map a b` is an isomorphism in `SSet.{u}` for all `a, b : B`
   (all-degree full faithfulness),
2. every `(enrichedYonedaEmbedding B).obj a` is cofibrant, and
3. `(enrichedYonedaEmbedding B).obj a` is fibrant (hence bifibrant) if and only if every
   `x ⟶[SSet.{u}] a` is a Kan complex. -/
theorem exists_fullyFaithful_simplicialModelEmbedding (B : SmallSimplicialCategory.{u}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    let D := SimplicialPresheafCategory B
    ∃ (P : ModelCategory D) (I_D J_D : MorphismProperty D)
      (_ : IsSmall.{u} I_D) (_ : IsSmall.{u} J_D),
      IsLocallyPresentable.{u} D ∧
      (letI := P
       cofibrations D = weakSaturation.{u} I_D ∧
       trivialCofibrations D = weakSaturation.{u} J_D ∧
       IsSimplicialModelCategory.{u} D ∧
       (∀ a b : B, IsIso ((enrichedYonedaEmbedding B).map a b)) ∧
       (∀ a : B, IsCofibrant ((enrichedYonedaEmbedding B).obj a)) ∧
       (∀ a : B, IsFibrant ((enrichedYonedaEmbedding B).obj a) ↔
         ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex)) := by
  let := kanQuillenModelCategory.{u}
  obtain ⟨_, hSmallI, hSmallJ, _, _⟩ := KanModelStructure.combinatorial.{u}
  obtain ⟨P, _, _, _, _, _, hLP, hP, _⟩ :=
    exists_simplicialModelCategory_simplicialPresheafCategory B
  let T := selfEnrichedTensors SSet.{u}
  refine ⟨P,
    evaluationGenerators (fun x : Bᵒᵖ ↦ T.freeEvaluation x) SSet.modelCategoryQuillen.I,
    evaluationGenerators (fun x : Bᵒᵖ ↦ T.freeEvaluation x) SSet.modelCategoryQuillen.J,
    inferInstance, inferInstance, hLP, ?_⟩
  let := P
  exact ⟨hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.2,
    fun a b ↦ isIso_enrichedYonedaEmbedding_map B a b,
    fun a ↦ isCofibrant_enrichedYonedaEmbedding_of_projective B hP.1 a,
    fun a ↦ isFibrant_enrichedYonedaEmbedding_iff_of_projective B hP.2.2.1 a⟩

/-- **HTT Remark 1.2.6.2 (bifibrant embedding for locally Kan `B` + straightening via
Corollary 4.2.4.7)**: For any locally Kan small simplicial categories `I` and `B` and any
homotopy coherent diagram `p : N(I) ⟶ N(B)`, `B` embeds fully faithfully into the bifibrant
objects of the combinatorial simplicial model category `SimplicialPresheafCategory B`, and
`p` can be straightened to the nerve of a strict enriched functor `Q : I ⟶ C` after replacing
`B` by a categorically equivalent locally Kan simplicial category `C`. -/
theorem exists_simplicialModelEmbedding_and_strictCoherentDiagram
    (I B : SmallSimplicialCategory.{u})
    [∀ a b : I, (a ⟶[SSet.{u}] b).KanComplex]
    [hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex]
    (p : simplicialNerveFunctor.obj I ⟶ simplicialNerveFunctor.obj B) :
    (letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
     let D := SimplicialPresheafCategory B
     ∃ (P : ModelCategory D) (I_D J_D : MorphismProperty D)
       (_ : IsSmall.{u} I_D) (_ : IsSmall.{u} J_D),
       IsLocallyPresentable.{u} D ∧
       (letI := P
        cofibrations D = weakSaturation.{u} I_D ∧
        trivialCofibrations D = weakSaturation.{u} J_D ∧
        IsSimplicialModelCategory.{u} D ∧
        (∀ a b : B, IsIso ((enrichedYonedaEmbedding B).map a b)) ∧
        (∀ a : B, IsCofibrant ((enrichedYonedaEmbedding B).obj a) ∧
          IsFibrant ((enrichedYonedaEmbedding B).obj a)))) ∧
    (∃ (C : SmallSimplicialCategory.{u}) (_ : ∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex)
      (Q : I ⟶ C) (j : simplicialNerveFunctor.obj B ⟶ simplicialNerveFunctor.obj C),
      SimplicialMap.IsCategoricalEquivalence j ∧
      AreHomotopic (p ≫ j) (simplicialNerveFunctor.map Q)) := by
  refine ⟨?_, exists_strictCoherentDiagram I p⟩
  obtain ⟨P, I_D, J_D, hI_D, hJ_D, hLP, hCofGen, hTrivCofGen, hSimp, hIso, hCof, hFib⟩ :=
    exists_fullyFaithful_simplicialModelEmbedding B
  refine ⟨P, I_D, J_D, hI_D, hJ_D, hLP, ?_⟩
  let := P
  exact ⟨hCofGen, hTrivCofGen, hSimp, hIso, fun a ↦ ⟨hCof a, (hFib a).2 (fun x ↦ hB x a)⟩⟩

end

end HigherToposTheory.EnrichedPresheafEmbeddingComplete
