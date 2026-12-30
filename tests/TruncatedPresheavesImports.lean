module
import HigherToposTheory.Chapter5.TruncatedPresheaves

/-!
Narrow-import witnesses for the truncated objects of HTT Remark 5.5.8.26.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace TruncatedPresheavesImportTests

-- A presheaf in `P_Σ(C)` is truncated there exactly when it is truncated in `𝒫(C)`.
example {C : SSet.{u}} [C.Quasicategory]
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌) (k : ℤ) :
    IsTruncatedObject k F ↔ IsTruncatedObject (C := printedPresheaves C) k F.val :=
  (isTruncatedObject_productPreservingPresheaves_iff F k).trans
    (isTruncatedObject_printedPresheaves_iff F.val k).symm

end TruncatedPresheavesImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.LeftFibrationCovariantZigzag.isHomotopyTruncated_fiber_iff,
  ``HigherToposTheory.isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff,
  ``HigherToposTheory.isTruncatedObject_fullSubcategory_printedPresheaves_iff]
