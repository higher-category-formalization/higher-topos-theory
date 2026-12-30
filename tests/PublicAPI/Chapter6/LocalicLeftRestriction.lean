module

import HigherToposTheory

-- LocalicLeftRestriction (HTT Lemma 6.4.5.5)
example : List Lean.Name :=
  [``HigherToposTheory.categoricalEquivalences_of_fullyFaithful_comp,
    ``HigherToposTheory.truncatedYonedaRestriction,
    ``HigherToposTheory.leftExactRestriction_comp_truncatedYonedaRestriction,
    ``HigherToposTheory.isFullyFaithful_leftExactLeftAdjointYonedaRestriction,
    ``HigherToposTheory.PresheafYonedaLeftExact,
    ``HigherToposTheory.PresheafLeftExactCriterion,
    ``HigherToposTheory.LocalicTruncatedYonedaFullyFaithful,
    ``HigherToposTheory.localicLeftRestrictionEquivalence_of,
    ``HigherToposTheory.localicRestrictionEquivalence_of
]
