module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Sheaves with values in a quasicategory (HTT Notation 6.3.5.16)
example : List Lean.Name := [
  ``HigherToposTheory.universalToposSheafMorphisms_preservesSmallLimits_iff,
  ``HigherToposTheory.isLeftExact_limitPreservingFunctors_evaluation,
  ``HigherToposTheory.isLeftExact_limitPreservingFunctors_ι,
  ``HigherToposTheory.isFinal_limitPreservingFunctors_iff,
  ``HigherToposTheory.preservesSmallLimits_const_of_isFinal,
  ``HigherToposTheory.exists_isFinal_limitPreservingFunctors,
  ``HigherToposTheory.smallSpaceSheaves,
  ``HigherToposTheory.largeSheaves_eq_limitPreservingFunctors,
  ``HigherToposTheory.isFinal_largeSheaves_iff,
  ``HigherToposTheory.exists_isFinal_largeSheaves]
