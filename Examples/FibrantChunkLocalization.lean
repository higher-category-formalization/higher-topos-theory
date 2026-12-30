module

import HigherToposTheory.Chapter3.EnrichedModel.FibrantChunkLocalization
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.AmbientChunk
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# The localized fibrant part of a small chunk of simplicial sets

HTT Lemma A.3.6.17 for the Kan–Quillen model structure on simplicial sets, enriched over itself
by its internal hom. Example A.3.4.4 (`isChunk_top`) and Lemma A.3.4.15 (`exists_smallChunk`)
give a small chunk `U ∋ Δ[0]` of `sSet`. The point `Δ[0]` is a Kan complex, so it lies in `U_f`,
and its identity is one of the inverted weak equivalences. For every attachment
`[1]_S ⟶ E ⟶ [1]~_S` (one exists, by factorization in the model structure on `Cat_S`),
`U° ⟶ U_f[W⁻¹]` is a weak equivalence.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.FibrantChunkLocalization

noncomputable section

attribute [local instance] kanQuillenModelCategory enrichedCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`; the `attribute [-instance]` ends with the section.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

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

/-- **HTT Lemma A.3.6.17** for a small chunk `U ∋ Δ[0]` of `sSet`: the point lies in `U_f`, its
identity is one of the inverted weak equivalences, and `U° ⟶ U_f[W⁻¹]` is a weak equivalence. -/
example : ∃ U : ObjectProperty SSet.{0}, ∃ _ : Small.{0} U.FullSubcategory,
    EnrichedChunk.IsChunk SSet.{0} U ∧ fibrantPart U Δ[0] ∧
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∀ {E : EnrichedCat.{0, 1, 0} SSet.{0}} (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}) (_ : i ≫ e = walkingArrowToIsomorphism SSet.{0})
      [Cofibration i] [WeakEquivalence e],
      WeakEquivalence (bifibrantChunkInclusion SSet.{0} U ≫
        toEnrichedLocalization i (fun w : chunkWeakEquivalences SSet.{0} U ↦ w.1)) := by
  have hS := isExcellentModelCategory_kan.{0}
  have hAe : IsEnrichedModelCategory SSet.{0} SSet.{0} := isEnrichedModelCategory_self
  have hA : IsCombinatorialModelCategory.{0} SSet.{0} :=
    ⟨hS.isLocallyPresentable, hS.exists_cofibrationGenerators,
      hS.exists_trivialCofibrationGenerators⟩
  let U₀ : ObjectProperty SSet.{0} := ObjectProperty.ofObj fun _ : PUnit.{1} ↦ Δ[0]
  obtain ⟨U, hU₀, hUs, hU, -⟩ := EnrichedChunk.exists_smallChunk (isChunk_top hS hA hAe) U₀
  have hΔ : U Δ[0] := hU₀ _ (ObjectProperty.ofObj_apply _ PUnit.unit)
  have : IsFibrant (Δ[0] : SSet.{0}) := by
    have : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [isFibrant_iff]
    infer_instance
  exact ⟨U, inferInstance, hU, ⟨hΔ, this⟩, fun i e he _ _ ↦
    hS.weakEquivalence_bifibrantChunk_toFibrantLocalization
      (hAe.modelTensors hAe.tensored.some) hU i e he⟩

end

end HigherToposTheory.Examples.FibrantChunkLocalization
