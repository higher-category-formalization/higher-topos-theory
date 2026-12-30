module

import HigherToposTheory

-- LocalicRestrictionComparison (HTT Lemma 6.4.5.5, first reduction)
example : List Lean.Name :=
  [``HigherToposTheory.funLeftWith,
    ``HigherToposTheory.funRightWith,
    ``HigherToposTheory.pairedWith,
    ``HigherToposTheory.leftEndpointWith,
    ``HigherToposTheory.rightEndpointWith,
    ``HigherToposTheory.rlp_leftEndpointWith,
    ``HigherToposTheory.rlp_rightEndpointWith,
    ``HigherToposTheory.RestrictionData,
    ``HigherToposTheory.resLeft,
    ``HigherToposTheory.resRight,
    ``HigherToposTheory.pairedRestriction,
    ``HigherToposTheory.pairedRestriction_leftEndpointWith,
    ``HigherToposTheory.pairedRestriction_rightEndpointWith,
    ``HigherToposTheory.categoricalEquivalences_resRight_of_resLeft,
    ``HigherToposTheory.AdjunctionUnitTransformation.isUnit_restrict,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint',
    ``HigherToposTheory.IsLeftExact.of_areHomotopic_of_admitsFiniteColimits,
    ``HigherToposTheory.truncationRestrictionData,
    ``HigherToposTheory.leftExactRestriction,
    ``HigherToposTheory.geometricMorphisms_eq_funRightWith,
    ``HigherToposTheory.categoricalEquivalences_truncationRestriction_of_leftExactRestriction,
    ``HigherToposTheory.LocalicLeftRestrictionEquivalence,
    ``HigherToposTheory.localicRestrictionEquivalence_of_left
]
