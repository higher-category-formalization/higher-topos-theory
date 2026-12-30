module

import HigherToposTheory.Chapter5.AccessibleSubcategoryLimits
import HigherToposTheory.Chapter5.PresentablePosets

/-!
# Example for unconditional HTT Remark 5.4.7.13 on accessible ∞-categories

Verifies non-vacuously that `C = nerve (ULift.{1} Bool) : SSet.{1}` is an accessible
∞-category lying in `accessibleSubcategory.{0}` (neither discrete nor an ∞-topos), and
instantiates the unconditional HTT Remark 5.4.7.13 theorems on `accessibleSubcategory.{0}`.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.SubcategoryLimitClosureComplete
open HigherToposTheory.AccessibleSubcategoryLimits
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.AccessibleSubcategoryLimits

private abbrev C : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isAccessible_C : accessibleSubcategory.{0}.obj C := by
  have hPres : IsPresentableQuasicategory.{0, 1} C :=
    isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  exact accessibleSubcategory_obj_iff_isIndAccessible.2
    (isPresentableQuasicategory_iff_isIndAccessible.1 hPres).1

/-- `C = nerve (ULift.{1} Bool)` belongs to `accessibleSubcategory.{0}`, which unconditionally
satisfies all three Hypotheses (a), (b), and (c) of HTT Proposition 5.4.7.11 (HTT Remark 5.4.7.13,
second bullet), including `IsClosedUnderSmallLimitDiagrams` and homotopy pullback stability. -/
example :
    accessibleSubcategory.{0}.obj C ∧
    accessibleSubcategory.{0}.SatisfiesHomotopyPullbackLimitCriterion ∧
    IsClosedUnderSmallLimitDiagrams.{0} accessibleSubcategory.{0}.subcomplex ∧
    AdmitsSmallLimitsOfSize.{0, 2} (accessibleSubcategory.{0}.subcomplex : SSet.{2}) ∧
    PreservesSmallLimitsOfSize.{0, 2} accessibleSubcategory.{0}.subcomplex.ι ∧
    accessibleSubcategory.{0}.SatisfiesArrowObjectCriterion ∧
    accessibleSubcategory.{0}.SatisfiesArrowMorphismCriterion :=
  ⟨isAccessible_C,
    accessibleSubcategory_satisfiesHomotopyPullbackLimitCriterion.{0},
    accessibleSubcategory_isClosedUnderSmallLimitDiagrams.{0},
    accessibleSubcategory_remark_5_4_7_13.{0}⟩

end HigherToposTheory.Examples.AccessibleSubcategoryLimits
