module

import HigherToposTheory

/-! Public import checks for HTT Proposition 5.5.3.17 at the universe of `Pr^R`. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.PresentableSectionLocalization.IsStronglyReflectiveSubcategory.exists_small_isLocal_ambient,
   ``HigherToposTheory.PresentableSectionLocalization.IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint_ambient,
   ``HigherToposTheory.PresentableSectionLocalization.IsStronglyReflectiveSubcategory.iInf_ambient,
   ``HigherToposTheory.small_stdSimplex_one_ambient,
   ``HigherToposTheory.exists_leftAdjoint_edgeRestriction,
   ``HigherToposTheory.AmbientAccessibleSectionsStatement,
   ``HigherToposTheory.isAccessibleFunctorInAmbient_of_isAssociatedLeft,
   ``HigherToposTheory.exists_isKappaAccessible_sectionSpace_of_ambientAccessibleSections,
   ``HigherToposTheory.sectionPresentability_of_ambientAccessibleSections,
   ``HigherToposTheory.prR_isClosedUnderSmallLimitDiagrams_of_ambientAccessibleSections,
   ``HigherToposTheory.prR_admitsSmallLimits_and_preservesSmallLimits_of_ambientAccessibleSections]
