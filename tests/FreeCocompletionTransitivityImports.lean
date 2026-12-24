module

import HigherToposTheory.Chapter5.FreeCocompletionTransitivity

/-! Narrow-import regression test for `HigherToposTheory.Chapter5.FreeCocompletionTransitivity`
(HTT Proposition 5.3.6.11). -/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory

universe v

/-- Multi-step narrow-import check: given `𝒦`-free cocompletions `j i` and `𝒦'`-free cocompletions
`u₁`, `u₂`, there exists a `𝒦'`-colimit-preserving comparison `e : W₁ ⟶ W₂` which is both a
categorical equivalence in `SSet.categoricalEquivalences` and a
`SimplicialMap.IsCategoricalEquivalence`. -/
example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂) :
    ∃ e : W₁ ⟶ W₂, PreservesColimitsIndexedBy 𝒦' e ∧
      SimplicialMap.IsCategoricalEquivalence e ∧
      AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂) := by
  obtain ⟨e, he, _, hcomm⟩ :=
    IsFreeCocompletion.exists_finProduct_comparison h𝒦 hR hj hu₁ hu₂
  exact ⟨e, he,
    IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison h𝒦 hR hj hu₁ hu₂ he hcomm,
    hcomm⟩

example : List Lean.Name := [
  ``HigherToposTheory.functorsCarryingToColimits_colimitDiagramsIndexedBy,
  ``HigherToposTheory.diagramCollectionProd,
  ``HigherToposTheory.finProductDiagramCollection,
  ``HigherToposTheory.admitsColimitsIndexedBy_functorsCarryingToColimits,
  ``HigherToposTheory.isColimitDiagram_functorsCarryingToColimits_iff,
  ``HigherToposTheory.preservesColimitsIndexedBy_functorsCarryingToColimits_ι,
  ``HigherToposTheory.categoricalEquivalences_finProduct_restriction,
  ``HigherToposTheory.IsFreeCocompletion.finProduct_transitivity,
  ``HigherToposTheory.IsFreeCocompletion.exists_finProduct_comparison,
  ``HigherToposTheory.IsFreeCocompletion.categoricalEquivalences_finProduct_comparison,
  ``HigherToposTheory.IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison,
  ``HigherToposTheory.IsFreeCocompletion.finProduct_comparison_unique,
  ``HigherToposTheory.IsFreeCocompletion.finProduct_comparisonSpace_contractibleKan]
