module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresentableTruncationLeftAdjoints

/-!
# Example for HTT Corollary 5.5.6.22 for presentable ∞-categories

The nerve `C` of the two-element lattice `Bool`, in the universe of the large presentable
∞-categories, is presentable by HTT Remark 5.5.2.5. It is not an ∞-topos, so the ∞-topos case of
the corollary does not apply to it. For `n = -2`, the truncation `τ≤(-2) C` is a proper full
subcategory, because the least element is not final. The corollary gives a truncation functor
`L : C ⟶ τ≤(-2) C` for which precomposition `FunLeft (τ≤(-2) C) Δ[0] ⟶ FunLeft C Δ[0]` is an
equivalence, where `Δ[0]` is a `(-1)`-category.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableTruncationLeftAdjoints

private abbrev C : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentable_C : IsPresentableQuasicategory.{0, 1} C :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- The least element of `Bool` is not `(-2)`-truncated in `C`, and the truncation functor of
`C` onto `τ≤(-2) C` induces an equivalence on left adjoints into `Δ[0]`. -/
example :
    nerveEquiv.symm (ULift.up false) ∉ (truncatedObjects (-2) C).obj (op ⦋0⦌) ∧
    ∃ (L : C ⟶ (truncatedObjects (-2) C : SSet.{1}))
      (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects (-2) C).ι),
      let : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
      SimplicialMap.IsCategoricalEquivalence
        (truncationLeftAdjointPrecomposition (D := (Δ[0] : SSet.{1})) hL) := by
  let : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hT⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 h))
    have hle : ULift.up.{1} true ≤ ULift.up false := (hT.from (ULift.up true)).le
    exact absurd (ULift.up_le.1 hle) (by decide)
  · obtain ⟨L, hL, h⟩ :=
      IsPresentableQuasicategory.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence.{0, 0}
        isPresentable_C (n := -2) le_rfl
    exact ⟨L, hL, h _ ⟨(Δ[0] : SSet.{1}), 𝟙 _, isNCategory_stdSimplex_zero (-2 + 1),
      SimplicialMap.IsCategoricalEquivalence.id _⟩⟩

end HigherToposTheory.Examples.PresentableTruncationLeftAdjoints
