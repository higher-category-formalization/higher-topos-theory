module

import HigherToposTheory

-- HTT Theorem 5.5.1.1 (Simpson's characterizations of presentable ∞-categories)
example : List Lean.Name :=
  [ ``HigherToposTheory.SimpsonTheorem.HasColimitsInAllCompactSubcategories,
    ``HigherToposTheory.SimpsonTheorem.HasColimitsInAccessibleCompactSubcategory,
    ``HigherToposTheory.SimpsonTheorem.HasKappaClosedIndPresentation,
    ``HigherToposTheory.SimpsonTheorem.IsAccessiblePresheafLocalization,
    ``HigherToposTheory.SimpsonTheorem.HasCompactColimitGenerators,
    ``HigherToposTheory.SimpsonTheorem.isAccessiblePresheafLocalization_tfae,
    ``HigherToposTheory.SimpsonTheorem.hasColimitsInAllCompactSubcategories_of_presentable,
    ``HigherToposTheory.SimpsonTheorem.HasColimitsInAllCompactSubcategories.hasColimitsInAccessibleCompactSubcategory,
    ``HigherToposTheory.SimpsonTheorem.HasColimitsInAccessibleCompactSubcategory.hasKappaClosedIndPresentation,
    ``HigherToposTheory.SimpsonTheorem.HasKappaClosedIndPresentation.isPresentable,
    ``HigherToposTheory.SimpsonTheorem.isAccessiblePresheafLocalization_of_presentable,
    ``HigherToposTheory.SimpsonTheorem.IsAccessiblePresheafLocalization.hasCompactColimitGenerators,
    ``HigherToposTheory.SimpsonTheorem.HasCompactColimitGenerators.isPresentable,
    ``HigherToposTheory.SimpsonTheorem.simpsonPresentability_tfae,
    ``HigherToposTheory.SimpsonTheorem.isPresentableQuasicategory_tfae ]
