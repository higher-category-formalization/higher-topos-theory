module

import HigherToposTheory.Chapter7.HypercompletionExistence

/-!
Import and exposure check for `HigherToposTheory.Chapter7.HypercompletionExistence`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsInfinityTopos.isStronglySaturated_infinityConnectiveEdges,
  ``IsInfinityTopos.isSmallGeneratedStronglySaturated_infinityConnectiveEdges,
  ``IsInfinityTopos.exists_isNConnective_top_mem_hypercompletion,
  ``IsInfinityTopos.isReflectiveSubcategory_hypercompleteObjects,
  ``IsInfinityTopos.isAccessibleLeftExactLocalization_hypercompleteObjects,
  ``IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion,
  ``IsInfinityTopos.isInfinityTopos_hypercompletion,
  ``IsInfinityTopos.isCotopologicalLocalization_hypercompleteObjects,
  ``IsInfinityTopos.isFinal_of_isNConnectiveObject_top_hypercompletion,
  ``IsInfinityTopos.hypercompletion_hypercompletion_eq_top,
  ``IsInfinityTopos.geometricFunctorsHypercompletionInclusion_ι,
  ``IsInfinityTopos.isIso_geometricFunctorsHypercompletionInclusion,
  ``IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete]

-- The generating set in HTT Proposition 6.5.2.8 consists of `∞`-connective morphisms.
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ T : Set ((Δ[1] : SSet.{u + 1}) ⟶ X), Small.{u} T ∧
      ∀ f ∈ T, IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv f)) := by
  obtain ⟨T, hT, hTX, -⟩ := hX.isSmallGeneratedStronglySaturated_infinityConnectiveEdges
  exact ⟨T, hT, fun f hf ↦ hTX hf⟩
