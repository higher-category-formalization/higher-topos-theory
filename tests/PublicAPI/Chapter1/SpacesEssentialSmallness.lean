module

import HigherToposTheory

-- SpacesEssentialSmallness (HTT Remark 1.2.16.4, Hub #4963)
example : List Lean.Name :=
  [``HigherToposTheory.not_small_isomorphismClasses_spaces,
   ``HigherToposTheory.not_hasCardinalLT_isomorphismClasses_spaces,
   ``HigherToposTheory.not_isEssentiallyKappaSmall_spaces,
   ``HigherToposTheory.not_isEssentiallySmall_spaces,
   ``HigherToposTheory.not_isEssentiallySmallQuasicategory_spaces,
   ``HigherToposTheory.isEssentiallySmall_succ_spaces,
   ``HigherToposTheory.isEssentiallySmall_succ_uliftFunctor_spaces,
   ``HigherToposTheory.not_isEssentiallySmall_largeSpaces,
   ``HigherToposTheory.not_categoricalEquivalences_uliftFunctor_spaces_largeSpaces,
   ``HigherToposTheory.not_categoricalEquivalences_largeSpaces_uliftFunctor_spaces,
   ``HigherToposTheory.spacesValueUniverseLift_isFullyFaithful_and_not_categoricalEquivalences,
   ``HigherToposTheory.IsEssentiallySmallSpace.small_π₀,
   ``HigherToposTheory.isEssentiallySmallSpace_discreteKan_iff,
   ``HigherToposTheory.not_isEssentiallySmallSpace_discreteKan_type,
   ``HigherToposTheory.isEmpty_iso_spacesValueUniverseLift_discreteKan_type]
