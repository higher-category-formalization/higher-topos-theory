module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresentableTruncationPresentability

/-!
# Example for HTT Remark 5.5.6.21 for presentable ∞-categories

The nerve `C` of the two-element lattice `Bool`, in the universe of large presentable
∞-categories, is presentable by HTT Remark 5.5.2.5. It is not an ∞-topos, so the
∞-topos specialization does not apply to it. For `k = -2`, the truncation `τ≤(-2) C`
is a proper full subcategory (since `false` is not final). Remark 5.5.6.21 applies
unconditionally to give presentability of `τ≤(-2) C` and `τ≤0 C`, and ordinary / local
presentability of `Disc(C)`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableTruncationPresentability

private abbrev C : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentable_C : IsPresentableQuasicategory.{0, 1} C :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- `false` is not `(-2)`-truncated in `C`, yet `τ≤(-2) C` is presentable and `Disc(C)`
is an ordinary (and locally) presentable category. -/
example :
    nerveEquiv.symm (ULift.up false) ∉ (truncatedObjects (-2) C).obj (op ⦋0⦌) ∧
    IsPresentableQuasicategory.{0, 1} (truncatedObjects (-2) C : SSet.{1}) ∧
    IsOrdinaryPresentable.{0} (discreteObjectsCategory C) ∧
    IsLocallyPresentable.{0} (discreteObjectsCategory C) := by
  refine ⟨fun h ↦ ?_,
    isPresentable_C.isPresentableQuasicategory_truncatedObjects.{0, 0} (k := -2) le_rfl,
    isPresentable_C.isOrdinaryPresentable_discreteObjectsCategory.{0, 0},
    isPresentable_C.isLocallyPresentable_discreteObjectsCategory.{0, 0}⟩
  obtain ⟨hT⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 h))
  have hle : ULift.up.{1} true ≤ ULift.up false := (hT.from (ULift.up true)).le
  exact absurd (ULift.up_le.1 hle) (by decide)

end HigherToposTheory.Examples.PresentableTruncationPresentability
