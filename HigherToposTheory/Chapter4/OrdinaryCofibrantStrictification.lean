module

public import HigherToposTheory.Chapter4.OrdinaryStrictificationWeights
public import HigherToposTheory.Chapter4.SimplicialWeightedDiagramColimit
public import HigherToposTheory.Chapter4.CoherentDiagramFactorization
import HigherToposTheory.Chapter1.EnrichedDiagramQuillenPostcomposition
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Pointwise cofibrant same-target strictification

The weighted colimit of the resolved representables gives a cofibrant
span. The strict endpoint uses the actual ordinary augmentation and
the weighted colimit takes values in the supplied model category.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.OrdinaryStrictificationWeights
open HigherToposTheory.CoherentDiagramFactorization

namespace HigherToposTheory.OrdinaryCofibrantStrictification

universe u a h

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I] {A : Type a} [Category.{h} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "Src" => coherentRealization.obj (nerve I)
local notation "Dst" => discreteSimplicialCategory (Cat.of I)

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

/-- A strict pointwise cofibrant diagram and the literal span between the
original diagram and its restriction along the ordinary augmentation. -/
structure Result (F : EnrichedFunctorCategory SSet.{u} Src A) where
  strict : I ⥤ A
  cofibrant : ∀ j, IsCofibrant (strict.obj j)
  span : CofibrantSpan F ((restriction A (coherentRealizationOrdinaryAugmentation I)).obj
    (EnrichedFunctorCategory.of (DiscreteIndex.enrich strict)))

/-- Realize the source weights in the given model category. The projective
models are used on weights, and cofibrancy of the original diagram is tested
at its original objects. -/
def strictification [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x)) : Result F := by
  let weights := resolution I
  letI := weights.model
  let ε := coherentRealizationOrdinaryAugmentation I
  let L := SimplicialWeightedDiagramColimit.enriched T F.toEnrichedFunctor R
  let q := SimplicialWeightedDiagramColimit.isQuillenAdjunction T F.toEnrichedFunctor R hT hF
    weights.model weights.fibrations_eq weights.weakEquivalences_eq
  let H := (postcompose L).obj weights.coherent
  let G := (postcompose L).obj weights.strict
  let G₀ := DiscreteIndex.forget G.toEnrichedFunctor
  let F₀ := EnrichedFunctorCategory.of (DiscreteIndex.enrich G₀)
  have he₀ : G = F₀ :=
    congrArg EnrichedFunctorCategory.of (DiscreteIndex.enrich_forget G.toEnrichedFunctor).symm
  have he : (postcompose L).obj ((restriction _ ε).obj weights.strict) =
      (restriction A ε).obj F₀ := by
    rw [← he₀]
    change EnrichedFunctorCategory.of ((ε.comp _ weights.strict.toEnrichedFunctor).comp _ L) =
      EnrichedFunctorCategory.of (ε.comp _ (weights.strict.toEnrichedFunctor.comp _ L))
    exact congrArg EnrichedFunctorCategory.of (HigherToposTheory.EnrichedFunctor.comp_assoc ε _ _)
  let a := (postcompose L).map weights.toYoneda ≫
    SimplicialWeightedDiagramColimit.yonedaComparison T F.toEnrichedFunctor R
  let b := (postcompose L).map weights.toStrict ≫ eqToHom he
  refine ⟨G₀, ?_, ⟨H, a, b, ?_, ?_, ?_⟩⟩
  · intro j
    let := weights.cofibrant_strict j
    exact q.isCofibrant_obj (weights.strict.toEnrichedFunctor.obj j)
  · intro x
    let := weights.cofibrant_coherent x
    exact q.isCofibrant_obj (weights.coherent.toEnrichedFunctor.obj x)
  · intro x
    let := weights.cofibrant_coherent x
    let : IsCofibrant ((EnrichedFunctorCategory.of (enrichedYonedaEmbedding Src)).toEnrichedFunctor.obj x) :=
      isCofibrant_enrichedYonedaEmbedding_of_projective Src weights.cofibrations_eq x
    let := ((mem_trivialFibrations_iff _).1 (weights.toYoneda_trivialFibration x)).2
    have h : WeakEquivalence ((enrichedUnderlying L).map (component weights.toYoneda x)) :=
      q.map_weakEquivalence_of_cofibrant _
    dsimp only [a]
    rw [component_comp, postcompose_map_component]
    let := SimplicialWeightedDiagramColimit.yonedaComparison_isIso T F.toEnrichedFunctor R x
    let : WeakEquivalence (component (SimplicialWeightedDiagramColimit.yonedaComparison
      T F.toEnrichedFunctor R) x) := (weakEquivalence_iff _).2 ((weakEquivalences A).of_isIso _)
    infer_instance
  · intro x
    let := weights.cofibrant_coherent x
    let : IsCofibrant (((restriction _ ε).obj weights.strict).toEnrichedFunctor.obj x) :=
      weights.cofibrant_strict (ε.obj x)
    let := weights.toStrict_weakEquivalence x
    have h : WeakEquivalence ((enrichedUnderlying L).map (component weights.toStrict x)) :=
      q.map_weakEquivalence_of_cofibrant _
    dsimp only [b]
    rw [component_comp, postcompose_map_component]
    have : IsIso (component (eqToHom he) x) := by
      change IsIso ((evaluation x).map (eqToHom he))
      exact ((evaluation x).mapIso (eqToIso he)).isIso_hom
    let : WeakEquivalence (component (eqToHom he) x) :=
      (weakEquivalence_iff _).2 ((weakEquivalences A).of_isIso _)
    infer_instance

omit [ModelCategory A] in
private theorem forget_postcompose
    {P : Type*} [Category* P] [EnrichedOrdinaryCategory SSet.{u} P]
    (W : EnrichedFunctorCategory SSet.{u} Dst P) (L : EnrichedFunctor SSet.{u} P A) :
    DiscreteIndex.forget ((postcompose L).obj W).toEnrichedFunctor =
      DiscreteIndex.forget W.toEnrichedFunctor ⋙ enrichedUnderlying L := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun j k f ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (eHomEquiv SSet.{u}).injective
  change eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm
    (DiscreteIndex.point f ≫ (W.toEnrichedFunctor.comp _ L).map j k)) =
      eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm
        (eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm
          (DiscreteIndex.point f ≫ W.toEnrichedFunctor.map j k)) ≫ L.map _ _))
  simp only [Equiv.apply_symm_apply, EnrichedFunctor.comp, Category.assoc]

/-- The strict endpoint is the weighted colimit of the strict diagram
from the chosen resolution. -/
theorem strictification_strict [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x)) :
    (strictification T R hT F hF).strict =
      DiscreteIndex.forget (resolution I).strict.toEnrichedFunctor ⋙
        SimplicialWeightedDiagramColimit.left T F.toEnrichedFunctor R :=
  forget_postcompose (resolution I).strict _

/-- The strict terminal replacement required for this particular output of
the source weight construction. -/
@[expose] def HasCompatibleReplacement {F : EnrichedFunctorCategory SSet.{u} Src A} (r : Result F) : Prop :=
  ∃ (G : I ⥤ A) (i : r.strict ⟶ G),
    (∀ j, IsFibrant (G.obj j)) ∧ (∀ j, trivialCofibrations A (i.app j))

/-- A pointwise weak equivalence into a strict fibrant diagram extends the
span and allows its apex to be made pointwise bifibrant. -/
theorem Result.exists_bifibrantSpan_of_weakReplacement
    {F : EnrichedFunctorCategory SSet.{u} Src A} (r : Result F)
    (T : EnrichedTensors SSet.{u} A)
    (hA : PullbackComparisonModelAxiom (eHomFunctor SSet.{u} A))
    (hF : ∀ x, IsFibrant (F.toEnrichedFunctor.obj x))
    {G : I ⥤ A} (i : r.strict ⟶ G)
    (hG : ∀ j, IsFibrant (G.obj j)) (hi : ∀ j, WeakEquivalence (i.app j)) :
    ∃ (s : CofibrantSpan F ((restriction A (coherentRealizationOrdinaryAugmentation I)).obj
        (EnrichedFunctorCategory.of (DiscreteIndex.enrich G)))),
      ∀ x, IsFibrant (s.apex.toEnrichedFunctor.obj x) := by
  let q := coherentRealizationOrdinaryAugmentation I
  let i' := (restriction A q).map (DiscreteIndex.enrichTransformation i)
  let s : CofibrantSpan F ((restriction A q).obj
      (EnrichedFunctorCategory.of (DiscreteIndex.enrich G))) :=
    { apex := r.span.apex
      left := r.span.left
      right := r.span.right ≫ i'
      cofibrant_apex := r.span.cofibrant_apex
      weak_left := r.span.weak_left
      weak_right := fun x ↦ by
        have := r.span.weak_right x
        dsimp only [i']
        rw [component_comp, restriction_map_component, DiscreteIndex.enrichTransformation_component]
        let := hi (q.obj x)
        infer_instance }
  exact s.exists_pointwiseBifibrant T hA hF (fun x ↦ hG (q.obj x))

/-- Compatible replacement gives a pointwise bifibrant strict diagram, with
a span whose two legs are enriched natural and pointwise weak equivalences. -/
theorem Result.exists_bifibrantSpan
    {F : EnrichedFunctorCategory SSet.{u} Src A} (r : Result F)
    (T : EnrichedTensors SSet.{u} A)
    (hA : PullbackComparisonModelAxiom (eHomFunctor SSet.{u} A))
    (hF : ∀ x, IsFibrant (F.toEnrichedFunctor.obj x))
    (hr : HasCompatibleReplacement r) :
    ∃ (G : I ⥤ A)
      (_ : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j))
      (s : CofibrantSpan F ((restriction A (coherentRealizationOrdinaryAugmentation I)).obj
        (EnrichedFunctorCategory.of (DiscreteIndex.enrich G)))),
      ∀ x, IsFibrant (s.apex.toEnrichedFunctor.obj x) := by
  obtain ⟨G, i, hfib, hi⟩ := hr
  refine ⟨G, fun j ↦ ⟨?_, hfib j⟩,
    r.exists_bifibrantSpan_of_weakReplacement T hA hF i hfib
      (fun j ↦ ((mem_trivialCofibrations_iff _).1 (hi j)).2)⟩
  let := r.cofibrant j
  let := ((mem_trivialCofibrations_iff _).1 (hi j)).1
  exact isCofibrant_of_cofibration (i.app j)

end

end HigherToposTheory.OrdinaryCofibrantStrictification
