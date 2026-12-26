module

import HigherToposTheory.Chapter3.EnrichedModel.ChunkDiagramHomotopyLimit
import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Proposition A.3.6.16 over Kan complexes: the hypotheses are met

`HigherToposTheory.EnrichedModel.IsExcellentModelCategory.isHomotopyLimit_chunkLocalizationDiagram`
is applied to the Kan–Quillen model structure on simplicial sets, which is excellent and
Cartesian, with `A = sSet` enriched over itself by internal homs and the one-point poset
`A' = {⊤}`, with `C_⊤` the initial simplicial category. Hypothesis (a) holds because `C_⊤` is
cofibrant and Lemma A.3.4.15 gives a small chunk `U ∋ Δ[0]` which is a `C_⊤`-chunk, which is
also (c). Hypothesis (b) holds because `C_⊤` is initial and `{a ≠ ⊤}` is empty: the empty
diagram is its own projectively cofibrant replacement and the comparison map is an isomorphism.
An attachment `[1]_S ⟶ E ⟶ [1]~_S` exists by factorization in the model structure on `Cat_Δ`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.EvaluationMap
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.Examples.ChunkDiagramHomotopyLimit

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

open scoped Simplicial

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The Kan–Quillen model structure on simplicial sets is combinatorial. -/
theorem sSet_isCombinatorial : IsCombinatorialModelCategory.{0} SSet.{0} :=
  ⟨KanModelStructure.combinatorial.1,
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩,
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩⟩

/-- The projective model structure on `sSet^C` (Proposition A.3.3.2). -/
@[instance_reducible] def sSetProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial
    isEnrichedModelCategory_self C).choose

local instance (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) := sSetProjective C

theorem sSetProjective_isProjective (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    IsProjectiveModel SSet.{0} C SSet.{0} :=
  (exists_projectiveModel isExcellentModelCategory_kan sSet_isCombinatorial
    isEnrichedModelCategory_self C).choose_spec

/-- The initial simplicial category, which has no objects. -/
abbrev emptyCat : EnrichedCat.{0, 1, 0} SSet.{0} :=
  letI := isExcellentModelCategory_kan.{0}.enrichedModel
  ⊥_ _

/-- The initial simplicial category is initial. -/
def emptyCatIsInitial : IsInitial emptyCat :=
  letI := isExcellentModelCategory_kan.{0}.enrichedModel
  initialIsInitial

theorem emptyCat_isCofibrant :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    IsCofibrant emptyCat := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  rw [IsCofibrant, show initial.to emptyCat = 𝟙 _ from initial.hom_ext _ _]
  infer_instance

/-- A small chunk `U ∋ Δ[0]` of `sSet` which is an `emptyCat`-chunk (Lemma A.3.4.15). -/
theorem exists_diagramChunk : ∃ U : ObjectProperty SSet.{0}, ∃ _ : Small.{0} U.FullSubcategory,
    U Δ[0] ∧ IsDiagramChunk SSet.{0} emptyCat U := by
  let U₀ : ObjectProperty SSet.{0} := ObjectProperty.ofObj fun _ : PUnit.{1} ↦ Δ[0]
  obtain ⟨U, hU₀, hUs, -, hU, -⟩ := exists_diagramChunks isExcellentModelCategory_kan
    sSet_isCombinatorial isEnrichedModelCategory_self (fun _ : PUnit.{1} ↦ (emptyCat : Type))
    (fun _ ↦ sSetProjective_isProjective _) U₀
  exact ⟨U, inferInstance, hU₀ _ (ObjectProperty.ofObj_apply _ PUnit.unit), hU PUnit.unit⟩

/-- The one-point diagram at the initial simplicial category. -/
abbrev pointDiagram : PUnit.{1} ⥤ EnrichedCat.{0, 1, 0} SSet.{0} :=
  (Functor.const PUnit.{1}).obj emptyCat

/-- Hypothesis (b) for the one-point diagram at the initial simplicial category. -/
theorem pointDiagram_isHomotopyColimit :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    letI := isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
    IsHomotopyColimit (topCocone pointDiagram) := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  let := isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat
  have : IsEmpty (BelowTop PUnit.{1}) := ⟨fun a ↦ a.2 (Subsingleton.elim _ _)⟩
  let R : ProjectiveCofibrantReplacement (belowTopInclusion ⋙ pointDiagram) :=
    { diagram := belowTopInclusion ⋙ pointDiagram
      hom := 𝟙 _
      weakEquivalence := fun j ↦ isEmptyElim j
      cofibrant := fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨⟨{
        l := { app := fun j ↦ isEmptyElim j, naturality := fun j ↦ isEmptyElim j }
        fac_left := by ext j; exact isEmptyElim j
        fac_right := by ext j; exact isEmptyElim j }⟩⟩⟩ }
  refine ⟨R, ?_⟩
  have : IsIso (R.comparison (topCocone pointDiagram)) :=
    ⟨⟨emptyCatIsInitial.to _, colimit.hom_ext fun j ↦ isEmptyElim j, emptyCatIsInitial.hom_ext _ _⟩⟩
  infer_instance

/-- The enriched walking arrow has a factorization `[1]_S ⟶ E ⟶ [1]~_S` into a cofibration and
a weak equivalence, so the conclusion below is not vacuous in the attachment. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∃ (E : EnrichedCat.{0, 1, 0} SSet.{0}) (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}), i ≫ e = walkingArrowToIsomorphism SSet.{0} ∧
      Cofibration i ∧ WeakEquivalence e := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  let F := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism SSet.{0})
  exact ⟨F.Z, F.i, F.p, F.fac, (cofibration_iff _).2 F.hi, (weakEquivalence_iff _).2 F.hp.2⟩

/-- **HTT Proposition A.3.6.16** for simplicial sets, the one-point poset with `C_⊤` the initial
simplicial category, and a small `C_⊤`-chunk `U ∋ Δ[0]`: hypotheses (a), (b) and (c) hold. -/
example : ∃ U : ObjectProperty SSet.{0}, ∃ _ : Small.{0} U.FullSubcategory, U Δ[0] ∧
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∀ {E : EnrichedCat.{0, 1, 0} SSet.{0}} (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}), i ≫ e = walkingArrowToIsomorphism SSet.{0} →
      Cofibration i → WeakEquivalence e →
      letI := isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
      letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
        hasLimitsOfSize_of_isLocallyPresentable
      IsHomotopyLimit (topCone (chunkLocalizationDiagram isEnrichedModelCategory_self U i
        pointDiagram (fun _ ↦ sSetProjective_isProjective _))) := by
  obtain ⟨U, _, hΔ, hU⟩ := exists_diagramChunk
  exact ⟨U, inferInstance, hΔ, fun i e he hi hwe ↦
    isExcellentModelCategory_kan.isHomotopyLimit_chunkLocalizationDiagram sSet_isCombinatorial
      isEnrichedModelCategory_self pointDiagram (fun _ ↦ sSetProjective_isProjective _) U
      (fun _ ↦ ⟨emptyCat_isCofibrant, hU⟩) pointDiagram_isHomotopyColimit i e he hi hwe⟩

end

end HigherToposTheory.Examples.ChunkDiagramHomotopyLimit
