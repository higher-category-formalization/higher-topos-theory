module

public import HigherToposTheory.Chapter2.CoherentDiagramFree
public import HigherToposTheory.Chapter1.GeometricKanLifting
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Projective factorizations of enriched diagrams

The generating families are the free diagrams on the simplicial boundaries
and horns. Evaluation computes colimits on the original values, so the
domains of these generators are finitely presentable.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

variable (B : SmallSimplicialCategory.{u})

/-- Projective fibrations have Kan fibration components. -/
@[expose] def projectiveFibrations : MorphismProperty (SimplicialPresheafDiagram B) :=
  fun _ _ a ↦ ∀ b : B, modelCategoryQuillen.J.rlp (component a b)

/-- Projective weak equivalences have weak homotopy equivalence components. -/
@[expose] def projectiveWeakEquivalences : MorphismProperty (SimplicialPresheafDiagram B) :=
  fun _ _ a ↦ ∀ b : B, simplicialGeometricWeakEquivalences (component a b)

/-- Projective trivial fibrations have trivial Kan fibration components. -/
@[expose] def projectiveTrivialFibrations : MorphismProperty (SimplicialPresheafDiagram B) :=
  fun _ _ a ↦ ∀ b : B, (monomorphisms SSet.{u}).rlp (component a b)

/-- Projective cofibrations are tested by lifting against objectwise trivial Kan fibrations. -/
@[expose] def projectiveCofibrations : MorphismProperty (SimplicialPresheafDiagram B) :=
  (projectiveTrivialFibrations B).llp

/-- Projective cofibrancy is the lifting property of the map from the initial diagram. -/
def ProjectivelyCofibrant (F : SimplicialPresheafDiagram B) : Prop :=
  projectiveCofibrations B (initial.to F)

/-- A projective lifting test induced by a generating family of simplicial maps. -/
def freeGenerators (G : MorphismProperty SSet.{u}) :
    MorphismProperty (SimplicialPresheafDiagram B) :=
  ofHoms (fun a : B × G.toSet ↦ (free a.1).map (G.homFamily a.2))

instance (G : MorphismProperty SSet.{u}) [IsSmall.{u} G] : IsSmall.{u} (freeGenerators B G) := by
  unfold freeGenerators
  infer_instance

theorem freeGenerators_rlp (G : MorphismProperty SSet.{u}) :
    (freeGenerators B G).rlp = fun _ _ a ↦ ∀ b, G.rlp (component a b) := by
  ext X Y p
  constructor
  · intro hp b K L i hi
    exact ((freeAdjunction b).hasLiftingProperty_iff i p).1
      (hp _ (ofHoms.mk ((b, ⟨Arrow.mk i, hi⟩) : B × G.toSet)))
  · intro hp K L i hi
    obtain ⟨⟨b, g⟩⟩ := hi
    exact ((freeAdjunction b).hasLiftingProperty_iff (G.homFamily g) p).2
      (hp b _ g.prop)

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private theorem freeGenerators_hasSmallObjectArgument (G : MorphismProperty SSet.{u}) [IsSmall.{u} G]
    (hG : ∀ {K L : SSet.{u}} (f : K ⟶ L), G f → K.Finite) :
    HasSmallObjectArgument.{u} (freeGenerators B G) := by
  have presentableDomains : IsCardinalForSmallObjectArgument (freeGenerators B G) Cardinal.aleph0.{u} :=
    { preservesColimit {A D X Y} f hf _ _ := by
        obtain ⟨⟨b, g⟩⟩ := hf
        let : (Arrow.left g.val).Finite := hG (G.homFamily g) g.prop
        let : (valueFunctor b).IsCardinalAccessible Cardinal.aleph0.{u} :=
          ⟨fun _ _ _ ↦ preservesColimitsOfShape_valueFunctor b⟩
        have := (freeAdjunction b).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} g.val.left
        infer_instance }
  exact ⟨.aleph0, inferInstance, inferInstance, presentableDomains⟩

private theorem boundarySmallObject :
    HasSmallObjectArgument.{u} (freeGenerators B modelCategoryQuillen.I) := by
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  apply freeGenerators_hasSmallObjectArgument
  rintro _ _ _ ⟨n⟩
  infer_instance

private theorem hornSmallObject :
    HasSmallObjectArgument.{u} (freeGenerators B modelCategoryQuillen.J) := by
  apply freeGenerators_hasSmallObjectArgument
  intro _ _ _ h
  simp only [modelCategoryQuillen.J, iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  infer_instance

theorem projectiveTrivialFibrations_eq :
    projectiveTrivialFibrations B = projectiveFibrations B ⊓ projectiveWeakEquivalences B := by
  ext F G a
  change (∀ b, (monomorphisms SSet.{u}).rlp (component a b)) ↔
    (∀ b, modelCategoryQuillen.J.rlp (component a b)) ∧
      (∀ b, simplicialGeometricWeakEquivalences (component a b))
  rw [← forall_and]
  apply forall_congr'
  intro b
  constructor
  · intro h
    have h' := antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h
    let : Fibration (component a b) := (SSet.modelCategoryQuillen.fibration_iff _).2 h'
    exact ⟨h', (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 h⟩
  · rintro ⟨hf, hw⟩
    let : Fibration (component a b) := (SSet.modelCategoryQuillen.fibration_iff _).2 hf
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 hw

/-- Every enriched diagram map has a functorial projective cofibration–trivial fibration
factorization. -/
theorem projectiveCofibration_factorization :
    HasFunctorialFactorization (projectiveCofibrations B) (projectiveTrivialFibrations B) := by
  have := boundarySmallObject B
  have h : (freeGenerators B modelCategoryQuillen.I).rlp = projectiveTrivialFibrations B := by
    unfold projectiveTrivialFibrations
    rw [freeGenerators_rlp, SSet.rlp_monomorphisms]
  rw [projectiveCofibrations, ← h]
  infer_instance

private theorem freeGenerators_horn_rlp :
    (freeGenerators B modelCategoryQuillen.J).rlp = projectiveFibrations B :=
  freeGenerators_rlp B _

private theorem projectiveFibration_llp_le_objectwise_anodyne {F G : SimplicialPresheafDiagram B}
    {f : F ⟶ G} (hf : (projectiveFibrations B).llp f) (b : B) :
    anodyneExtensions (component f b) := by
  have := hornSmallObject B
  rw [← freeGenerators_horn_rlp, llp_rlp_of_hasSmallObjectArgument] at hf
  let P := anodyneExtensions.{u}.inverseImage (valueFunctor b)
  let : IsWeaklySaturated.{u} P := by
    let : PreservesColimitsOfSize.{0, 0} (valueFunctor b) :=
      preservesSmallestColimits_of_preservesColimits _
    refine
      { of_isPushout := fun sq hi ↦ anodyneExtensions.of_isPushout (sq.map (valueFunctor b)) hi
        of_retract := fun h hi ↦ anodyneExtensions.of_retract (h.map (valueFunctor b)) hi
        isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ ?_
        isStableUnderCoproductsOfShape := fun J ↦ ?_ }
    · have : PreservesWellOrderContinuousOfShape J (valueFunctor b) := ⟨fun _ _ ↦ inferInstance⟩
      rw [isStableUnderTransfiniteCompositionOfShape_iff]
      intro _ _ i hi
      exact anodyneExtensions.transfiniteCompositionsOfShape_le J _
        (transfiniteCompositionsOfShape_map_of_preserves J (valueFunctor b) i hi)
    · constructor
      intro X Y cX cY hX hY g hg φ hφ
      exact IsStableUnderColimitsOfShape.condition (W := anodyneExtensions) (X ⋙ valueFunctor b)
        (Y ⋙ valueFunctor b) ((valueFunctor b).mapCocone cX) ((valueFunctor b).mapCocone cY)
        (isColimitOfPreserves _ hX) (isColimitOfPreserves _ hY) (Functor.whiskerRight g (valueFunctor b))
        (fun j ↦ hg j) ((valueFunctor b).map φ) (fun j ↦ by
          simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp, hφ])
  have hGen : freeGenerators B modelCategoryQuillen.J ≤ P := by
    rintro _ _ _ ⟨⟨x, g⟩⟩
    change anodyneExtensions (component ((free x).map (modelCategoryQuillen.J.homFamily g)) b)
    rw [free_map_component]
    exact (SSet.anodyneExtensions_eq_llp_rlp.symm ▸ le_llp_rlp modelCategoryQuillen.J
      (modelCategoryQuillen.J.homFamily g) g.prop).whiskerLeft _
  exact (retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
    (pushouts_le_iff.mpr (coproducts_le_iff.mpr hGen)))) _ hf

theorem projectiveFibrations_llp :
    (projectiveFibrations B).llp = projectiveCofibrations B ⊓ projectiveWeakEquivalences B := by
  apply le_antisymm
  · exact le_inf (antitone_llp (projectiveTrivialFibrations_eq B ▸ inf_le_left))
      (fun _ _ _ hf b ↦ ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (projectiveFibration_llp_le_objectwise_anodyne B hf b)).2)
  · intro F G f hf
    have := hornSmallObject B
    let d := factorizationData (freeGenerators B modelCategoryQuillen.J).rlp.llp
      (freeGenerators B modelCategoryQuillen.J).rlp f
    have hi : (projectiveFibrations B).llp d.i := freeGenerators_horn_rlp B ▸ d.hi
    have hp : projectiveFibrations B d.p := freeGenerators_horn_rlp B ▸ d.hp
    let : ModelCategory SSet.{u} := kanQuillenModelCategory
    have hw : projectiveWeakEquivalences B d.p := fun b ↦ by
      have hi' : weakEquivalences SSet.{u} (component d.i b) :=
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
          (projectiveFibration_llp_le_objectwise_anodyne B hi b)).2
      exact (weakEquivalences SSet.{u}).of_precomp _ _ hi' (by
        rw [← component_comp, d.fac]
        exact hf.2 b)
    have : HasLiftingProperty f d.p := hf.1 _ ((projectiveTrivialFibrations_eq B).symm ▸ ⟨hp, hw⟩)
    exact ((projectiveFibrations B).llp).of_retract (RetractArrow.ofLeftLiftingProperty d.fac) hi

/-- The model structure on the original enriched diagrams, with pointwise fibrations and
weak equivalences. -/
@[instance_reducible]
def projectiveModelCategory : ModelCategory (SimplicialPresheafDiagram B) := by
  let : CategoryWithCofibrations (SimplicialPresheafDiagram B) := ⟨projectiveCofibrations B⟩
  let : CategoryWithFibrations (SimplicialPresheafDiagram B) := ⟨projectiveFibrations B⟩
  let : CategoryWithWeakEquivalences (SimplicialPresheafDiagram B) := ⟨projectiveWeakEquivalences B⟩
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let : (weakEquivalences (SimplicialPresheafDiagram B)).HasTwoOutOfThreeProperty :=
    { comp_mem f g hf hg b := by
        rw [component_comp]
        exact (weakEquivalences SSet.{u}).comp_mem _ _ (hf b) (hg b)
      of_precomp f g hf h b := (weakEquivalences SSet.{u}).of_precomp _ _ (show weakEquivalences SSet.{u} _ from hf b) (by
        rw [← component_comp]
        exact h b)
      of_postcomp f g hg h b := (weakEquivalences SSet.{u}).of_postcomp _ _ (show weakEquivalences SSet.{u} _ from hg b) (by
        rw [← component_comp]
        exact h b) }
  let : IsWeakFactorizationSystem (cofibrations (SimplicialPresheafDiagram B))
      (trivialFibrations (SimplicialPresheafDiagram B)) := by
    change IsWeakFactorizationSystem (projectiveTrivialFibrations B).llp
      (projectiveFibrations B ⊓ projectiveWeakEquivalences B)
    have h : (freeGenerators B modelCategoryQuillen.I).rlp = projectiveTrivialFibrations B := by
      unfold projectiveTrivialFibrations
      rw [freeGenerators_rlp, SSet.rlp_monomorphisms]
    rw [← projectiveTrivialFibrations_eq, ← h]
    have := boundarySmallObject B
    exact ⟨rlp_llp_rlp _, rfl, inferInstance⟩
  let : IsWeakFactorizationSystem (trivialCofibrations (SimplicialPresheafDiagram B))
      (fibrations (SimplicialPresheafDiagram B)) := by
    change IsWeakFactorizationSystem (projectiveCofibrations B ⊓ projectiveWeakEquivalences B)
      (projectiveFibrations B)
    rw [← projectiveFibrations_llp, ← freeGenerators_horn_rlp]
    have := hornSmallObject B
    exact ⟨rlp_llp_rlp _, rfl, inferInstance⟩
  let : HasLimitsOfSize.{0, 0} (SimplicialPresheafDiagram B) := ⟨fun _ _ ↦ inferInstance⟩
  exact ModelCategory.mk' _

/-- Projective cofibrancy for the model structure is the original projective lifting test. -/
theorem projectiveModelCategory_isCofibrant_iff (F : SimplicialPresheafDiagram B) :
    letI := projectiveModelCategory B
    IsCofibrant F ↔ ProjectivelyCofibrant B F := by
  let := projectiveModelCategory B
  exact cofibration_iff _

/-- A Kan-valued enriched diagram admits a projectively cofibrant Kan-valued cover
by an objectwise trivial Kan fibration. -/
theorem exists_projectiveCofibrantCover (F : SimplicialPresheafDiagram B)
    (hF : ∀ b : B, (F.presheaf.value b).KanComplex) :
    ∃ (Q : SimplicialPresheafDiagram B) (q : Q ⟶ F),
      ProjectivelyCofibrant B Q ∧ (∀ b : B, (Q.presheaf.value b).KanComplex) ∧
        projectiveTrivialFibrations B q := by
  let := projectiveCofibration_factorization B
  let d := factorizationData (projectiveCofibrations B) (projectiveTrivialFibrations B) (initial.to F)
  refine ⟨d.Z, d.p, ?_, ?_, d.hp⟩
  · change projectiveCofibrations B (initial.to d.Z)
    rw [initialIsInitial.hom_ext (initial.to d.Z) d.i]
    exact d.hi
  · intro b
    have := hF b
    have hf : Fibration (component d.p b) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.antitone_rlp
        SSet.modelCategoryQuillen.J_le_monomorphisms _ (d.hp b))
    exact isFibrant_of_fibration (component d.p b)

end

end HigherToposTheory.SimplicialPresheafDiagram
