module

import HigherToposTheory

open HigherToposTheory

-- TruncatedTransformationAccessibility (HTT Lemma 6.5.2.5)
example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategory.exists_kappa_limitConeObjects_closed,
    ``HigherToposTheory.IsPresentableQuasicategory.exists_accessibleDiagonalFunctor,
    ``HigherToposTheory.IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedTransformation,
    ``HigherToposTheory.isIndAccessibleSubcategory_truncatedTransformation,
    ``HigherToposTheory.IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedHomotopy,
    ``HigherToposTheory.IsPresentableQuasicategory.isIndAccessibleSubcategory_truncatedMorphismProperty]
