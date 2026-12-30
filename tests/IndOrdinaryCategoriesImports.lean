module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``discretePresheaf,
    ``isIndObject_discretePresheaf_iff,
    ``presheafπ₀,
    ``bijective_presheafπ₀_map,
    ``presheafπ₀DiscretePresheafIso,
    ``isTruncatedObject_discretePresheaf,
    ``nonempty_iso_discretePresheaf,
    ``isIndObject_iff_of_iso,
    ``isTruncatedObject_of_isIndObject_nerve,
    ``isIndObject_nerve_iff_presheafπ₀,
    ``homotopyCategoryIndObjectsNerveEquivalence,
    ``homotopyCategoryIndObjectsNerveEquivalenceInclusionIso,
    ``isCategoricalEquivalence_nerveUnit_indObjects_nerve,
    ``exists_isCategoricalEquivalence_indObjects_nerve_ind,
    ``exists_isCategoricalEquivalence_indObjects_nerve_ind_self,
    ``equivalenceIndOfIndObjectsNerve,
    ``equivalenceIndOfIndObjectsNerveOfLocallySmall,
    ``evaluation_discretePresheaf,
    ``equivalenceIndOfIndObjectsNerveIso,
    ``nonempty_presheafπ₀_printedYonedaVertex_iso,
    ``isIndObject_printedYonedaVertex_nerve,
    ``indObjectsNerveYoneda,
    ``nonempty_homotopyCategoryIndObjectsNerveEquivalence_yoneda_iso,
    ``isFinitelyPresentable_ind_yoneda,
    ``hasFilteredColimitsOfSize_of_indObjects_nerve_equivalence,
    ``exists_fullyFaithful_compact_generators_of_indObjects_nerve_equivalence]
