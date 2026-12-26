module

import HigherToposTheory.Chapter3.EnrichedModel.CofibrantChunkEvaluation
import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# The bijection (★) of Proposition A.3.6.16: the hypotheses are met

`HigherToposTheory.EnrichedModel.EvaluationMap.bijective_compChunkEvaluation` is stated for an
arbitrary excellent model category `S`. Here `S` is the Kan–Quillen model structure on simplicial
sets, `A = sSet` enriched over itself by internal homs, `C` the initial simplicial category,
which is cofibrant, and `U ∋ Δ[0]` a small chunk which is a `C`-chunk, provided by
Lemma A.3.4.15 (`exists_diagramChunks`). For every small simplicial category `D`, composition with
the evaluation `C ⊗ (U^C)° → U°` is a bijection `Hom_{hCat_Δ}(D, (U^C)°) → Hom_{hCat_Δ}(C ⊗ D, U°)`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.EvaluationMap

namespace HigherToposTheory.Examples.CofibrantChunkEvaluation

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

/-- **The bijection (★)** for simplicial sets, the initial simplicial category `C` and a small
`C`-chunk `U ∋ Δ[0]`. -/
example : ∃ U : ObjectProperty SSet.{0}, ∃ _ : Small.{0} U.FullSubcategory, U Δ[0] ∧
    ∀ D : EnrichedCat.{0, 1, 0} SSet.{0}, Function.Bijective
      (compChunkEvaluation isExcellentModelCategory_kan sSet_isCombinatorial
        isEnrichedModelCategory_self emptyCat (sSetProjective_isProjective _) U D) := by
  obtain ⟨U, _, hΔ, hU⟩ := exists_diagramChunk
  exact ⟨U, inferInstance, hΔ, bijective_compChunkEvaluation _ _ _ _ _ emptyCat_isCofibrant U hU⟩

end

end HigherToposTheory.Examples.CofibrantChunkEvaluation
