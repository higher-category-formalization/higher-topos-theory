module

public import HigherToposTheory.Chapter5.TruncationLeftAdjoints
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.TruncationReflection

/-!
# Universal property of truncation for presentable ∞-categories

[HTT Corollary 5.5.6.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516),
April 2017, printed p. 498. Let `C` and `D` be presentable ∞-categories, and suppose that `D` is
equivalent to an `(n + 1)`-category. Then composition with `τ≤n` induces an equivalence
`FunL (τ≤n C) D ⟶ FunL (C, D)`.

`IsPresentableQuasicategory.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence`
proves this for every presentable `C` and `n ≥ -2`. The truncation functor `L : C ⟶ τ≤n C` exists
by HTT Proposition 5.5.6.18 (`TruncationReflection.exists_accessibleTruncationReflection`), and
precomposition with it is an equivalence by
`truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory`, which holds for
every left adjoint of the inclusion `τ≤n C ⟶ C`. The ∞-category `D` need not be presentable.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u w

namespace HigherToposTheory

/-- **HTT Corollary 5.5.6.22.** Let `C` be a presentable ∞-category and `n ≥ -2`. The truncation
functor `L : C ⟶ τ≤n C` exists, and precomposition with it is an equivalence
`FunLeft (τ≤n C) D ⟶ FunLeft C D` for every `D` which is equivalent to an `(n + 1)`-category. -/
theorem IsPresentableQuasicategory.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {n : ℤ} (hn : -2 ≤ n) :
    ∃ (L : C ⟶ (truncatedObjects n C : SSet.{max (u + 1) w}))
      (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι),
      ∀ (D : SSet.{max (u + 1) w}) [D.Quasicategory],
        (∃ (E : SSet.{max (u + 1) w}) (e : E ⟶ D), IsNCategory (n + 1) E ∧
          SimplicialMap.IsCategoricalEquivalence e) →
        SimplicialMap.IsCategoricalEquivalence
          (truncationLeftAdjointPrecomposition (D := D) hL) := by
  obtain ⟨-, L, hL, -⟩ := TruncationReflection.exists_accessibleTruncationReflection hn
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC)
  exact ⟨L, hL, fun _ _ hD ↦
    truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory hn hL hD⟩

end HigherToposTheory
