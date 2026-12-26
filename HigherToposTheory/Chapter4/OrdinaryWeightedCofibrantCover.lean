module

public import HigherToposTheory.Chapter4.OrdinaryCofibrantStrictification
import all HigherToposTheory.Chapter4.SimplicialWeightedDiagramColimit
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRestriction
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Strict weak cofibrant covers of ordinary diagrams

First take a pointwise cofibrant cover on the coherent realization of the
ordinary nerve. Restrict the ordinary representables to the coherent index
and use the weighted-colimit adjunction to descend this cover along the
ordinary augmentation. The resolved representables supply the weak
equivalence test on the resulting strict comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedPresheafEmbedding HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.SimplicialWeightedDiagramColimit
open HigherToposTheory.EnrichedModel.DiagramCurrying
open scoped Simplicial

namespace HigherToposTheory.OrdinaryWeightedCofibrantCover

universe u v w

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf _
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

variable {B D : SmallSimplicialCategory.{u}} (e : B ⟶ D)

private abbrev rep (j : D) : SimplicialPresheaf B :=
  (NativeCoherentOpposite.opHom e).comp SSet.{u} (representablePresheaf D j)

private abbrev reps : EnrichedFunctor SSet.{u} D (SimplicialPresheafCategory B) :=
  (enrichedYonedaEmbedding D).comp SSet.{u}
    (enrichedRestriction SSet.{u} (NativeCoherentOpposite.opHom e))

private theorem rep_action (j : D) (x y : B) :
    (rep e j).action x y =
      e.map x y ▷ (e.obj y ⟶[SSet.{u}] j) ≫ eComp SSet.{u} (e.obj x) (e.obj y) j := by
  change (β_ _ _).hom ≫ uncurry
    (e.map x y ≫ (representablePresheaf D j).map (op (e.obj y)) (op (e.obj x))) = _
  rw [uncurry_natural_left, ← id_tensorHom, ← BraidedCategory.braiding_naturality_assoc, tensorHom_id]
  change e.map x y ▷ _ ≫ (representablePresheaf D j).action (e.obj x) (e.obj y) = _
  rw [representablePresheaf_action]
  rfl

private theorem reps_map_π (j k : D) (x : B) :
    (reps e).map j k ≫ diagramEnrichedHomProjection (rep e j) (rep e k) (op x) =
      curry (eComp SSet.{u} (e.obj x) j k) := by
  change ((enrichedYonedaEmbedding D).map j k ≫
    (enrichedRestriction SSet.{u} (NativeCoherentOpposite.opHom e)).map _ _) ≫ _ = _
  rw [Category.assoc]
  erw [enrichedRestriction_map_projection (NativeCoherentOpposite.opHom e)
    ((enrichedYonedaEmbedding D).obj j) ((enrichedYonedaEmbedding D).obj k) (op x)]
  exact enrichedYonedaEmbedding_map_projection D j k (e.obj x)

private def restrictRep (b : B) :
    (enrichedYonedaEmbedding B).obj b ⟶ (reps e).obj (e.obj b) :=
  homOfOrdinaryComponents (fun x : Bᵒᵖ ↦ e.map x.unop b)
    ((action_naturality_iff_enriched B
      (F := representablePresheaf B b) (G := rep e (e.obj b)) (fun x ↦ e.map x b)).1 (by
        intro x y
        rw [representablePresheaf_action, rep_action, e.map_comp, tensorHom_def'_assoc]))

private def restrictYoneda :
    EnrichedFunctorCategory.of (enrichedYonedaEmbedding B) ⟶
      (restriction _ e).obj (EnrichedFunctorCategory.of (reps e)) :=
  homOfOrdinaryComponents (restrictRep e) (by
    intro x y
    apply EnrichedPresheafEmbedding.diagramEnrichedHom_ext
    intro d
    simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π]
    change ((enrichedYonedaEmbedding B).map x y ≫
        diagramEnrichedHomProjection _ _ (op d)) ≫
          eHomWhiskerLeft SSet.{u} _ (component (restrictRep e y) (op d)) =
      e.map x y ≫ ((reps e).map (e.obj x) (e.obj y) ≫
        diagramEnrichedHomProjection _ _ (op d)) ≫
          eHomWhiskerRight SSet.{u} (component (restrictRep e x) (op d)) _
    erw [enrichedYonedaEmbedding_map_projection B x y d, reps_map_π e (e.obj x) (e.obj y) d]
    simp only [restrictRep, component_homOfOrdinaryComponents]
    apply uncurry_injective
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight, uncurry_natural_right,
      ← Category.assoc (e.map x y), uncurry_pre_app, uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    change eComp SSet.{u} d x y ≫ e.map d y =
      e.map d x ▷ (x ⟶[SSet.{u}] y) ≫
        (e.obj d ⟶[SSet.{u}] e.obj x) ◁ e.map x y ≫ eComp SSet.{u} (e.obj d) (e.obj x) (e.obj y)
    rw [← tensorHom_def_assoc, e.map_comp])

private def mapRep {A : Type v} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{u} A]
    (e : B ⟶ D) (H : EnrichedFunctor SSet.{u} D A)
    {F : EnrichedFunctorCategory SSet.{u} B A}
    (p : F ⟶ (restriction A e).obj (EnrichedFunctorCategory.of H)) (j : D) :
    (reps e).obj j ⟶ (right F.toEnrichedFunctor).obj (H.obj j) := by
  let m (d : B) : (rep e j).value d ⟶ (mappingWeight F.toEnrichedFunctor (H.obj j)).value d :=
    H.map (e.obj d) j ≫ eHomWhiskerRight SSet.{u} (component p d) (H.obj j)
  refine homOfOrdinaryComponents (F := EnrichedFunctorCategory.of (rep e j))
    (G := EnrichedFunctorCategory.of (mappingWeight F.toEnrichedFunctor (H.obj j)))
    (fun d ↦ m d.unop)
    ((action_naturality_iff_enriched B m).1 ?_)
  intro x y
  have hx := component_naturality p x y
  change _ = (e.map x y ≫ H.map (e.obj x) (e.obj y)) ≫ _ at hx
  have h := EnrichedChunkPathObject.Span.compose_naturality (component p x) (component p y)
    (𝟙 (H.obj j)) (F.toEnrichedFunctor.map x y) (m y)
    (e.map x y ≫ H.map (e.obj x) (e.obj y)) (H.map (e.obj y) j) hx
    (by simp only [eHomWhiskerLeft_id, Category.comp_id, m])
  rw [eHomWhiskerLeft_id, Category.comp_id, tensorHom_def'_assoc] at h
  rw [rep_action, mappingWeight_action, Category.assoc]
  change e.map x y ▷ (e.obj y ⟶[SSet.{u}] j) ≫ eComp SSet.{u} _ _ _ ≫
      H.map (e.obj x) j ≫ eHomWhiskerRight SSet.{u} (component p x) _ = _
  rw [← tensorHom_id, H.map_comp_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  exact h.symm

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A]
  [EnrichedOrdinaryCategory SSet.{u} A]

set_option hygiene false in
local notation "Src" => coherentRealization.obj (nerve I)
set_option hygiene false in
local notation "Dst" => discreteSimplicialCategory (Cat.of I)
set_option hygiene false in
local notation "ε" => coherentRealizationOrdinaryAugmentation.{u} I

private abbrev strictReps (I : Type u) [SmallCategory I] :
    EnrichedFunctor SSet.{u} Dst (SimplicialPresheafCategory Src) :=
  reps (coherentRealizationOrdinaryAugmentation.{u} I)

private abbrev native (X : I ⥤ A) :=
  (restriction A ε).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich X))

variable (X : I ⥤ A) {F : EnrichedFunctorCategory SSet.{u} Src A} (a : F ⟶ (restriction A ε).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich X)))

private abbrev toHomWeight (j : I) :
    (strictReps I).obj j ⟶ (right F.toEnrichedFunctor).obj (X.obj j) :=
  mapRep ε (DiscreteIndex.enrich X) a j

private theorem rep_arrow {j k : I} (f : j ⟶ k) (d : Src) :
    component ((DiscreteIndex.forget (strictReps I)).map f) (op d) =
      (ρ_ _).inv ≫ ((ε).obj d ⟶[SSet.{u}] (j : Dst)) ◁ DiscreteIndex.point f ≫
        eComp SSet.{u} ((ε).obj d) (j : Dst) (k : Dst) := by
  change component ((eHomEquiv SSet.{u}).symm
    (DiscreteIndex.point f ≫ (strictReps I).map j k)) (op d) = _
  rw [component_eHomEquiv_symm, Category.assoc]
  erw [reps_map_π ε (j : Dst) (k : Dst) d]
  rw [enrichedOrdinaryCategorySelf_homEquiv_symm, uncurry', uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

private theorem rep_arrow_map {j k : I} (f : j ⟶ k) (d : Src) :
    component ((DiscreteIndex.forget (strictReps I)).map f) (op d) ≫
      (DiscreteIndex.enrich X).map ((ε).obj d) k =
      (DiscreteIndex.enrich X).map ((ε).obj d) j ≫
        eHomWhiskerLeft SSet.{u} (X.obj ((ε).obj d)) (X.map f) := by
  rw [rep_arrow f d, Category.assoc, Category.assoc]
  erw [(DiscreteIndex.enrich X).map_comp ((ε).obj d) (j : Dst) (k : Dst)]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    DiscreteIndex.point_enrich, tensorHom_def_assoc]
  exact (rightUnitor_inv_naturality_assoc ((DiscreteIndex.enrich X).map ((ε).obj d) (j : Dst)) _).symm

private def homWeightNat :
    DiscreteIndex.forget (strictReps I) ⟶ X ⋙ right F.toEnrichedFunctor where
  app j := toHomWeight X a j
  naturality j k f := by
    apply ordinaryComponent_ext
    rintro ⟨d⟩
    rw [component_comp, component_comp]
    change _ ≫ component (toHomWeight X a k) (op d) =
      component (toHomWeight X a j) (op d) ≫ component
        ((right F.toEnrichedFunctor).map (X.map f)) (op d)
    simp only [toHomWeight, mapRep, component_homOfOrdinaryComponents]
    rw [right_map_component, Category.assoc, ← eHom_whisker_exchange]
    have h := congrArg (fun t ↦ t ≫ eHomWhiskerRight SSet.{u} (component a d) (X.obj k))
      (rep_arrow_map X f d)
    simp only [Category.assoc] at h
    exact h

private abbrev targetWeight :=
  EnrichedFunctorCategory.of (DiscreteIndex.enrich (X ⋙ right F.toEnrichedFunctor))

private def homWeightEnriched :
    EnrichedFunctorCategory.of (strictReps I) ⟶ targetWeight (F := F) X :=
  (DiscreteIndex.restrictDiagramsFullyFaithful (I := I) (A := SimplicialPresheafCategory Src)).preimage
    (homWeightNat X a ≫ eqToHom (DiscreteIndex.forget_enrich (X ⋙ right F.toEnrichedFunctor)).symm)

private theorem homWeightEnriched_component (j : Dst) :
    component (homWeightEnriched X a) j = toHomWeight X a j := by
  have h := NatTrans.congr_app
    ((DiscreteIndex.restrictDiagramsFullyFaithful (I := I) (A := SimplicialPresheafCategory Src)).map_preimage
      (homWeightNat X a ≫ eqToHom (DiscreteIndex.forget_enrich (X ⋙ right F.toEnrichedFunctor)).symm)) j
  change component (homWeightEnriched X a) j = _ at h
  rw [NatTrans.comp_app, eqToHom_app] at h
  exact h.trans (Category.comp_id _)

variable [HasColimitsOfSize.{u,u} A]
  (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A)

private theorem yonedaMate (b : Src) :
    component (restrictYoneda ε ≫ (restriction _ ε).map (homWeightEnriched X a)) b =
      (adjunction T F.toEnrichedFunctor R).homEquiv _ _
        (component (yonedaComparison T F.toEnrichedFunctor R) b ≫ component a b) := by
  apply ordinaryComponent_ext
  rintro ⟨d⟩
  simp only [component_comp, restrictYoneda, component_homOfOrdinaryComponents,
    restriction_map_component, homWeightEnriched_component, restrictRep, toHomWeight, mapRep,
    adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  erw [component_ordinaryHomEquiv T F.toEnrichedFunctor
    (component (yonedaComparison T F.toEnrichedFunctor R) b ≫ component a b) (op d)]
  simp only [yonedaComparison, component_homOfOrdinaryComponents]
  change _ = T.homEquiv (F.toEnrichedFunctor.obj d) _ (X.obj ((ε).obj b))
    (incl T F.toEnrichedFunctor (representablePresheaf Src b) d ≫
      yonedaDesc T F.toEnrichedFunctor b ≫ component a b)
  rw [← Category.assoc _ (yonedaDesc T F.toEnrichedFunctor b), T.homEquiv_naturality,
    yonedaDesc, incl_desc, Equiv.apply_symm_apply]
  exact (component_naturality a d b).symm

open HigherToposTheory.OrdinaryStrictificationWeights
open HigherToposTheory.OrdinaryCofibrantStrictification

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A]

/-- Realizing the strict weights of a coherent weak cover of an ordinary
diagram gives a strict pointwise weak cover of that original diagram. -/
theorem strictification_exists_weakCover (hT : T.IsModelCompatible)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    (ha : ∀ x, WeakEquivalence (component a x)) :
    ∃ p : (strictification T R hT F hF).strict ⟶ X, ∀ j, WeakEquivalence (p.app j) := by
  rw [strictification_strict T R hT F hF]
  let W := resolution I
  let := W.model
  let L := left T F.toEnrichedFunctor R
  let M := right F.toEnrichedFunctor
  let adj := adjunction T F.toEnrichedFunctor R
  let q := isQuillenAdjunction T F.toEnrichedFunctor R hT hF
    W.model W.fibrations_eq W.weakEquivalences_eq
  let C := DiscreteIndex.forget W.strict.toEnrichedFunctor
  let z := restrictYoneda ε ≫ (restriction _ ε).map (homWeightEnriched X a)
  obtain ⟨b, hb⟩ := W.strict_hasDesc (W.toYoneda ≫ z)
  let θ : C ⟶ X ⋙ M := DiscreteIndex.restrictDiagrams.map b ≫
    eqToHom (DiscreteIndex.forget_enrich (X ⋙ M))
  let p : C ⋙ L ⟶ X := ((adj.whiskerRight I).homEquiv C X).symm θ
  have hp (j : I) : (adj.homEquiv (C.obj j) (X.obj j)) (p.app j) = component b j := by
    have hm := congrArg (fun α : C ⟶ X ⋙ M ↦ α.app j)
      (((adj.whiskerRight I).homEquiv C X).apply_symm_apply θ)
    change (((adj.whiskerRight I).homEquiv C X) p).app j = θ.app j at hm
    rw [Adjunction.homEquiv_unit, NatTrans.comp_app, Adjunction.whiskerRight_unit_app_app] at hm
    rw [Adjunction.homEquiv_unit]
    change _ = component b j
    exact hm.trans (by
      change (component b j) ≫ (eqToHom (DiscreteIndex.forget_enrich (X ⋙ M))).app j = _
      rw [eqToHom_app]
      exact Category.comp_id _)
  refine ⟨p, fun j ↦ ?_⟩
  let x := LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve I) (nerveEquiv.symm j)
  have hx : (ε).obj x = j := coherentRealizationOrdinaryAugmentation_vertex j
  suffices hp' : WeakEquivalence (p.app ((ε).obj x)) by
    exact hx ▸ hp'
  have hfac : L.map (component W.toStrict x) ≫ p.app ((ε).obj x) =
      L.map (component W.toYoneda x) ≫
        component (yonedaComparison T F.toEnrichedFunctor R) x ≫ component a x := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left]
    erw [hp ((ε).obj x), ← yonedaMate X a T R x]
    have he := congrArg (fun f ↦ component f x) hb
    simpa only [component_comp, restriction_map_component, z] using he
  let := W.cofibrant_coherent x
  let : IsCofibrant (((restriction _ ε).obj W.strict).toEnrichedFunctor.obj x) :=
    W.cofibrant_strict ((ε).obj x)
  let : IsCofibrant ((EnrichedFunctorCategory.of (enrichedYonedaEmbedding Src)).toEnrichedFunctor.obj x) :=
    isCofibrant_enrichedYonedaEmbedding_of_projective Src W.cofibrations_eq x
  let := W.toStrict_weakEquivalence x
  let := ((mem_trivialFibrations_iff _).1 (W.toYoneda_trivialFibration x)).2
  let : WeakEquivalence (L.map (component W.toStrict x)) := q.map_weakEquivalence_of_cofibrant _
  let : WeakEquivalence (L.map (component W.toYoneda x)) := q.map_weakEquivalence_of_cofibrant _
  let := yonedaComparison_isIso T F.toEnrichedFunctor R x
  let := ha x
  exact weakEquivalence_of_precomp_of_fac hfac

/-- An ordinary diagram admits a strict pointwise cofibrant cover by a
natural weak equivalence in the given simplicial model category. -/
theorem exists_pointwiseWeakCofibrantCover
    (hA : IsSimplicialModelCategory.{u} A) (X : I ⥤ A) :
    ∃ (Q : I ⥤ A) (q : Q ⟶ X), (∀ j, IsCofibrant (Q.obj j)) ∧
      (∀ j, WeakEquivalence (q.app j)) := by
  let := kanQuillen_isMonoidalModelCategory.{u}
  have h := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA
  obtain ⟨⟨T⟩, ⟨R⟩, hSM7⟩ := isEnrichedModelCategory_iff_pullbackComparison.1 h
  have hT := (T.isLeftQuillenBifunctor_iff R).1 (h.tensor T)
  obtain ⟨F, a, hF, ha⟩ := CoherentDiagramFactorization.exists_pointwiseCofibrantCover
    (native X) R hSM7
  obtain ⟨q, hq⟩ := strictification_exists_weakCover X a T R hT hF
    (fun x ↦ ((mem_trivialFibrations_iff _).1 (ha x)).2)
  exact ⟨(strictification T R hT F hF).strict, q,
    (strictification T R hT F hF).cofibrant, hq⟩

end

end HigherToposTheory.OrdinaryWeightedCofibrantCover
