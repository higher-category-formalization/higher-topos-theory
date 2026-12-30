module

import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
Examples for HTT Lemma 6.5.1.2.

1. In every ∞-topos and for every `n ≥ -2` there is a truncation functor `τ≤n`, and it preserves
   finite products. In particular this applies to the ∞-topos of spaces, so the hypotheses can be
   met.
2. The empty product: `τ≤n` carries final objects to final objects.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace TruncationFiniteProductsExamples

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- Every ∞-topos has an `n`-truncation functor for `n ≥ -2`, and it preserves finite products. -/
theorem exists_truncation_preservesFiniteProductCones (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ}
    (hn : -2 ≤ n) : ∃ τ : X ⟶ (truncatedObjects n X : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint τ (truncatedObjects n X).ι ∧
        PreservesFiniteProductCones (τ ≫ (truncatedObjects n X).ι) := by
  obtain ⟨τ, hτ⟩ := hX.isReflectiveSubcategory_truncated hn
  exact ⟨τ, hτ, hX.preservesFiniteProductCones_truncation hn hτ⟩

/-- For the ∞-topos of spaces, the `0`-truncation exists and preserves finite products. -/
example : ∃ τ : spaces.{u} ⟶ (truncatedObjects 0 spaces.{u} : SSet.{u + 1}),
    IsQuasicategoryLeftAdjoint τ (truncatedObjects 0 spaces.{u}).ι ∧
      PreservesFiniteProductCones (τ ≫ (truncatedObjects 0 spaces.{u}).ι) :=
  exists_truncation_preservesFiniteProductCones isInfinityTopos_spaces (by decide)

/-- The empty product: the `n`-truncation of a final object of an ∞-topos is final. -/
theorem isFinal_truncation (hX : IsInfinityTopos.{u, u + 1} X) {n : ℤ} (hn : -2 ≤ n)
    {τ : X ⟶ (truncatedObjects n X : SSet.{u + 1})}
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n X).ι) {o : X _⦋0⦌} (ho : IsFinal X o) :
    IsFinal X ((τ ≫ (truncatedObjects n X).ι).app (op ⦋0⦌) o) :=
  PreservesFiniteProductDiagrams.isFinal_image (hX.preservesFiniteProductCones_truncation hn hτ) ho

end TruncationFiniteProductsExamples
