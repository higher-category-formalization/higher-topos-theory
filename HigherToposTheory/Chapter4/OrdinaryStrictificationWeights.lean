module

public import HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import HigherToposTheory.Chapter1.EnrichedRightKanCanonical
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence

/-!
# Simplicial weights for strictification along the ordinary augmentation

Take a projective cofibrant replacement of the enriched Yoneda diagram
and left Kan extend it along the actual augmentation to the discrete
simplicial enrichment. Both model structures used in this step are on
diagrams of simplicial presheaves.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.OrdinaryStrictificationWeights

universe u

noncomputable section

attribute [local instance] kanQuillenModelCategory kanQuillen_isMonoidalModelCategory
  isMonoidal_weakEquivalences_kan

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

set_option backward.isDefEq.respectTransparency false

variable (I : Type u) [SmallCategory I]

local notation "Src" => coherentRealization.obj (nerve I)
local notation "Dst" => discreteSimplicialCategory (Cat.of I)
local notation "Psh" => SimplicialPresheafCategory Src

/-- The two pointwise projectively cofibrant weights and the span from the
resolved representables to the ordinary augmentation's restriction. -/
structure Resolution where
  model : ModelCategory Psh
  cofibrations_eq : letI := model
    cofibrations Psh = EnrichedFunctorCategory.projectiveCofibrations
  fibrations_eq : letI := model
    fibrations Psh = EnrichedFunctorCategory.projectiveFibrations
  weakEquivalences_eq : letI := model
    weakEquivalences Psh = EnrichedFunctorCategory.diagramWeakEquivalences
  coherent : EnrichedFunctorCategory SSet.{u} Src Psh
  strict : EnrichedFunctorCategory SSet.{u} Dst Psh
  toYoneda : coherent ⟶ EnrichedFunctorCategory.of (enrichedYonedaEmbedding Src)
  toStrict : coherent ⟶ (restriction Psh (coherentRealizationOrdinaryAugmentation I)).obj strict
  strict_hasDesc : ∀ {Y : EnrichedFunctorCategory SSet.{u} Dst Psh}
    (a : coherent ⟶ (restriction Psh (coherentRealizationOrdinaryAugmentation I)).obj Y),
    ∃ b : strict ⟶ Y, toStrict ≫ (restriction Psh (coherentRealizationOrdinaryAugmentation I)).map b = a
  cofibrant_coherent : letI := model
    ∀ x, IsCofibrant (coherent.toEnrichedFunctor.obj x)
  cofibrant_strict : letI := model
    ∀ j, IsCofibrant (strict.toEnrichedFunctor.obj j)
  projectiveCofibrations_initial_to_strict : letI := model
    ∃ (Z : EnrichedFunctorCategory SSet.{u} Dst Psh) (hZ : IsInitial Z),
      EnrichedFunctorCategory.projectiveCofibrations (hZ.to strict)
  toYoneda_trivialFibration : letI := model
    ∀ x, trivialFibrations Psh (component toYoneda x)
  toStrict_weakEquivalence : letI := model
    ∀ x, WeakEquivalence (component toStrict x)

private theorem exists_resolution : Nonempty (Resolution I) := by
  obtain ⟨M, _, _, _, _, _, hLP, hM, _⟩ :=
    exists_simplicialModelCategory_simplicialPresheafCategory Src
  let := M
  let := hLP
  obtain ⟨hc, hw, hf, hgen, hgen', hS, _⟩ := hM
  let T := hS.tensored.some
  let R := hS.cotensored.some
  have hT := (T.isLeftQuillenBifunctor_iff R).1 (hS.tensor T)
  let mainT := selfEnrichedTensors SSet.{u}
  let c := evaluationGenerators (fun x : Srcᵒᵖ ↦ mainT.freeEvaluation x)
    SSet.modelCategoryQuillen.I
  let j := evaluationGenerators (fun x : Srcᵒᵖ ↦ mainT.freeEvaluation x)
    SSet.modelCategoryQuillen.J
  have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hcomb : IsCombinatorialModelCategory.{u} Psh :=
    IsCombinatorialModelCategory.of_generators (I := c) (J := j) hgen hgen'
  have hV (K : SSet.{u}) : IsCofibrant K :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 (by infer_instance)
  obtain ⟨MC, hCC, hWC, hFC, _⟩ :=
    exists_projectiveEnrichedDiagramModel_of_combinatorial (C := (Src : Type u)) hV hcomb hS
  obtain ⟨MD, hCD, hWD, hFD, _⟩ :=
    exists_projectiveEnrichedDiagramModel_of_combinatorial (C := (Dst : Type u)) hV hcomb hS
  let := MC
  let := MD
  let ε := coherentRealizationOrdinaryAugmentation I
  have hε : enrichedWeakEquivalences SSet.{u} ε := by
    exact enrichedWeakEquivalences_kan.symm ▸ OriginalOrdinaryStrictModelComparison.ordinaryAugmentation_bergnerWeakEquivalence I
  let adj := extensionLeftAdjunction T R ε
  let q := extensionLeft_isQuillen_projective T R ε hFC hFD hWC hWD
  have hq := RestrictionEquivalence.isQuillenEquivalence_projective_of_isCombinatorial T R
    isExcellentModelCategory_kan hS hcomb ε hε hCC hCD hFC hFD hWC hWD
  let F := EnrichedFunctorCategory.of (enrichedYonedaEmbedding Src)
  let H := CofibrantObject.HoCat.resolutionObj F
  let p := CofibrantObject.HoCat.pResolutionObj F
  let G := (extensionLeft T R ε).obj H
  let η := adj.unit.app H
  let : IsCofibrant G := q.isCofibrant_obj H
  have hp : ∀ x, trivialFibrations Psh (component p x) := by
    have ht : trivialFibrations _ p := mem_trivialFibrations p
    exact fun x ↦ ⟨(hFC ▸ ht.1) x, (hWC ▸ ht.2) x⟩
  have hη : WeakEquivalence η := by
    let v := FibrantObject.HoCat.iResolutionObj G
    let Y := FibrantObject.HoCat.resolutionObj G
    let r := adj.homEquiv H Y v
    have hr : WeakEquivalence r := (q.left_isEquivalence_iff_criterion.1 hq.1 H Y r).2 (by
      dsimp only [r]
      rw [Equiv.symm_apply_apply]
      infer_instance)
    have hv : WeakEquivalence ((restriction Psh ε).map v) := by
      apply (weakEquivalence_iff _).2
      rw [hWC]
      intro x
      rw [restriction_map_component]
      exact (hWD ▸ mem_weakEquivalences v) (ε.obj x)
    have hh : η ≫ (restriction Psh ε).map v = r := (adj.homEquiv_unit H Y v).symm
    exact weakEquivalence_of_postcomp_of_fac hh
  have hCofI : c.rlp = trivialFibrations Psh :=
    (cofibrations_eq_weakSaturation_iff_rlp c).1 hgen
  have hG : EnrichedFunctorCategory.projectiveCofibrations (initial.to G) :=
    hCD ▸ mem_cofibrations (initial.to G)
  refine ⟨⟨M, hc, hf, hw, H, G, p, η, ?_, ?_, ?_, ⟨_, initialIsInitial, hG⟩, hp, ?_⟩⟩
  · intro Y a
    let b := (adj.homEquiv H Y).symm a
    refine ⟨b, (adj.homEquiv_unit H Y b).symm.trans ?_⟩
    exact (adj.homEquiv H Y).apply_symm_apply a
  · apply RestrictionEquivalence.isCofibrant_obj_of_projectiveCofibrations T R hV hT c hCofI
    exact hCC ▸ mem_cofibrations (initial.to H)
  · apply RestrictionEquivalence.isCofibrant_obj_of_projectiveCofibrations T R hV hT c hCofI
    exact hG
  · intro x
    exact (weakEquivalence_iff _).2 ((hWC ▸ (weakEquivalence_iff _).1 hη) x)

/-- A choice of the weight resolution for the actual coherent realization
of the ordinary nerve. -/
def resolution : Resolution I := (exists_resolution I).some

end

end HigherToposTheory.OrdinaryStrictificationWeights
