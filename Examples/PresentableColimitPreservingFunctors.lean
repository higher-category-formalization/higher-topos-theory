module

import HigherToposTheory.Chapter5.PresentableColimitPreservingFunctors
import HigherToposTheory.Chapter5.PresentablePosets

/-!
# Example for unconditional presentability of `Fun^L(C, D)` and `Fun^{L,L}(C × C', D)`

The nerve `C` of the two-element complete lattice `Bool`, in `SSet.{1}`, is presentable by
HTT Remark 5.5.2.5 and is neither an ∞-topos nor a presheaf category of spaces, so neither
the ∞-topos specialization nor the presheaf-domain specialization applies to it.
Applying `PresentableColimitPreservingFunctors` yields unconditionally that
`colimitPreservingFunctors C C`, `funL C C`, and `funLL C C C` are presentable.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.PresentableColimitPreservingFunctors
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.PresentableColimitPreservingFunctors

private abbrev C : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentable_C : IsPresentableQuasicategory.{0, 1} C :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- `Fun^L(C, C)` and `Fun^{L,L}(C × C, C)` are unconditionally presentable for the non-topos
presentable ∞-category `C = nerve (ULift.{1} Bool)`. -/
example :
    IsPresentableQuasicategory.{0, 1} (colimitPreservingFunctors.{0, 1} C C : SSet.{1}) ∧
    IsPresentableQuasicategory.{0, 1} (funL.{0, 1} C C : SSet.{1}) ∧
    IsPresentableQuasicategory.{0, 1} (funLL.{0, 1} C C C : SSet.{1}) :=
  ⟨isPresentableQuasicategory_colimitPreservingFunctors isPresentable_C isPresentable_C,
   isPresentableQuasicategory_funL isPresentable_C isPresentable_C,
   isPresentableQuasicategory_funLL isPresentable_C isPresentable_C isPresentable_C⟩

end HigherToposTheory.Examples.PresentableColimitPreservingFunctors
