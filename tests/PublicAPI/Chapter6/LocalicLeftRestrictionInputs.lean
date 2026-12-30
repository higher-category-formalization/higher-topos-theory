module

import HigherToposTheory

-- LocalicLeftRestrictionInputs (HTT Lemma 6.4.5.5)
example : List Lean.Name :=
  [``HigherToposTheory.presheafYonedaLeftExact,
    ``HigherToposTheory.presheafLeftExactCriterion,
    ``HigherToposTheory.IsInfinityTopos.hasSmallUniversalColimits_ambient,
    ``HigherToposTheory.presheafLeftExactCriterion_of,
    ``HigherToposTheory.localicRestrictionEquivalence_of_disjointEffective,
    ``HigherToposTheory.AreHomotopic.whiskerRight_comp,
    ``HigherToposTheory.areHomotopic_comp_pre,
    ``HigherToposTheory.isTruncatedObject_yoneda_of_isNCategory,
    ``HigherToposTheory.isFullyFaithful_funLeft_yonedaRestriction,
    ``HigherToposTheory.infinityToposTruncationReflective,
    ``HigherToposTheory.localicTruncatedYonedaFullyFaithful_of,
    ``HigherToposTheory.localicTruncatedYonedaFullyFaithful,
    ``HigherToposTheory.localicLeftRestrictionEquivalence,
    ``HigherToposTheory.localicRestrictionEquivalence,
    ``HigherToposTheory.localicRestrictionEquivalence_of_disjointEffective_truncationReflective,
    ``HigherToposTheory.infinityToposTruncationReflective_succ,
    ``HigherToposTheory.localicRestrictionEquivalence_succ_of_disjointEffective,
    ``HigherToposTheory.isIso_fullSubcategory_top_inclusion,
    ``HigherToposTheory.topTruncationRestriction,
    ``HigherToposTheory.topTruncationRestriction_ι_map,
    ``HigherToposTheory.categoricalEquivalences_topTruncationRestriction,
    ``HigherToposTheory.ENatLocalicRestrictionEquivalence,
    ``HigherToposTheory.eNatLocalicRestrictionEquivalence]
