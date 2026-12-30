module

import HigherToposTheory

open HigherToposTheory

-- PresentableTruncatedMorphisms (HTT Lemma 6.5.2.6)
example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategory.isCartesianFibration_arrowTarget,
    ``HigherToposTheory.PresentableTruncatedMorphisms.presentableHasPullbacks,
    ``HigherToposTheory.presentableTruncationReflective,
    ``HigherToposTheory.IsPresentableQuasicategory.isReflectiveSubcategory_truncatedMorphismProperty,
    ``HigherToposTheory.isClosedUnderIsomorphisms_truncatedMorphismProperty,
    ``HigherToposTheory.rightClassArrowObjects_truncatedEdges_eq_truncatedMorphismProperty,
    ``HigherToposTheory.IsPresentableQuasicategory.isAccessibleLocalization_truncatedMorphismProperty,
    ``HigherToposTheory.IsPresentableQuasicategory.isStronglyReflectiveSubcategory_truncatedMorphismProperty,
    ``HigherToposTheory.isStronglyReflectiveSubcategory_truncatedMorphismProperty,
    ``HigherToposTheory.IsPresentableQuasicategory.exists_accessibleTruncatedArrowReflector,
    ``HigherToposTheory.IsPresentableQuasicategory.exists_small_isLocal_truncatedMorphismProperty,
    ``HigherToposTheory.IsPresentableQuasicategory.isStronglyReflectiveSubcategory_rightClassArrowObjects_truncatedEdges]
