module

import HigherToposTheory

-- HTT Theorem 5.5.1.1 (Simpson's characterizations of presentable ∞-categories)
example : List Lean.Name :=
  [ ``HigherToposTheory.HasColimitsInAllCompactSubcategories,
    ``HigherToposTheory.HasColimitsInAccessibleCompactSubcategory,
    ``HigherToposTheory.HasKappaClosedIndPresentation,
    ``HigherToposTheory.IsAccessiblePresheafLocalization,
    ``HigherToposTheory.HasCompactColimitGenerators,
    ``HigherToposTheory.isAccessiblePresheafLocalization_tfae,
    ``HigherToposTheory.hasColimitsInAllCompactSubcategories_of_presentable,
    ``HigherToposTheory.HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory,
    ``HigherToposTheory.HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation,
    ``HigherToposTheory.HasKappaClosedIndPresentation.isPresentable,
    ``HigherToposTheory.isAccessiblePresheafLocalization_of_presentable,
    ``HigherToposTheory.IsAccessiblePresheafLocalization.hasCompactColimitGenerators,
    ``HigherToposTheory.HasCompactColimitGenerators.isPresentable,
    ``HigherToposTheory.simpsonPresentability_tfae,
    ``HigherToposTheory.isPresentableQuasicategory_tfae ]
