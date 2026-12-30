module

import HigherToposTheory

-- HypercompletePresheafLocalizations (HTT Remark 6.1.0.5)
example : List Lean.Name :=
  [``HigherToposTheory.isAccessible_rightAdjoint_of_isLeftExactPresheafLocalization,
    ``HigherToposTheory.isAccessible_localizationEndofunctor_of_isLeftExactPresheafLocalization,
    ``HigherToposTheory.isClosedUnderIsomorphisms_hypercompleteObjects,
    ``HigherToposTheory.restrictObjectProperty_eq_hypercompleteObjects_topologicalPart,
    ``HigherToposTheory.isAccessibleLeftExactLocalization_of_hypercompletion_eq_top,
    ``HigherToposTheory.exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercompletion_eq_top,
    ``HigherToposTheory.exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_presheaves,
    ``HigherToposTheory.exists_isKappaContinuousOfSize_and_isInfinityTopos_of_hypercomplete_printedPresheaves]
