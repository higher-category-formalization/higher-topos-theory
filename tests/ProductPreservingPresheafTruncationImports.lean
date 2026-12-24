module
import HigherToposTheory.Chapter7.ProductPreservingPresheafTruncation

/-!
Narrow-import witnesses for the truncation functor of HTT Remark 5.5.8.26.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace ProductPreservingPresheafTruncationImportTests

-- An object of `P_Σ(C)` with `n`-truncated values is equivalent to the truncation of an object.
example {C : SSet.{u}} [C.Quasicategory] {n : ℤ} (hn : -2 ≤ n)
    {τ : spaces.{u} ⟶ (truncatedObjects n spaces.{u} : SSet.{u + 1})}
    (hτ : IsQuasicategoryLeftAdjoint τ (truncatedObjects n spaces.{u}).ι)
    (F : (productPreservingPresheaves C : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ c : C _⦋0⦌, IsTruncatedObject n
      ((evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}).app (op ⦋0⦌) F.val)) :
    essentialImageProperty (productPreservingPostcomposition C
      (preservesFiniteProductCones_spacesTruncation hn hτ)) (.mk F) := by
  rw [essentialImageProperty_productPreservingTruncation C hn hτ]
  exact (isTruncatedObject_productPreservingPresheaves_iff F n).2 hF

-- The range of `n` contains `-2`.
example (C : SSet.{u}) [C.Quasicategory] : IsReflectiveSubcategory
    (truncatedObjectProperty (-2) (productPreservingPresheaves C : SSet.{u + 1})) :=
  isReflectiveSubcategory_truncated_productPreservingPresheaves C le_rfl

end ProductPreservingPresheafTruncationImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.isLocalizationEndofunctor_productPreservingTruncation,
  ``HigherToposTheory.exists_leftAdjoint_truncatedObjects_productPreservingPresheaves,
  ``HigherToposTheory.isLocalizationEndofunctor_productPreservingPostcomposition,
  ``HigherToposTheory.essentialImageProperty_productPreservingPostcomposition_iff,
  ``HigherToposTheory.productPreservingPostcomposition_value,
  ``HigherToposTheory.isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory,
  ``HigherToposTheory.essentialImageProperty_of_leftAdjoint_fullSubcategory]
