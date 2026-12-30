module

import HigherToposTheory

-- κ-small colimits on idempotent completions and compact-object restriction (toward HTT Proposition 5.5.7.10)
example : List Lean.Name :=
  [ ``HigherToposTheory.CompactlyGeneratedLocalization.PreservesKappaCompactObjects
  , ``HigherToposTheory.CompactlyGeneratedLocalization.IsIndKappaAccessible
  , ``HigherToposTheory.CompactlyGeneratedLocalization.IsKappaCompactlyGenerated
  , ``HigherToposTheory.CompactlyGeneratedLocalization.rexFunctorCategory
  , ``HigherToposTheory.CompactlyGeneratedLocalization.prLKappaFunctorCategory
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isFullyFaithful_comp
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isFullyFaithful_of_comp_right
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isIdempotentComplete_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isEssentiallySmallQuasicategory_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.hasSmallKappaFilteredColimits_isIdempotentComplete
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isIndKappaAccessible_hasSmallKappaFilteredColimits
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isIndKappaAccessible_isIdempotentComplete
  , ``HigherToposTheory.CompactlyGeneratedLocalization.admitsColimitsIndexedBy_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesColimitsIndexedBy_comp
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesColimitsIndexedBy_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesColimitsIndexedBy_of_areHomotopic
  , ``HigherToposTheory.CompactlyGeneratedLocalization.areHomotopic_vertexIso
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isKappaCompactObject_of_iso
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesKappaCompactObjects_iff_of_areHomotopic
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isKappaCompactObject_map_iff_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesKappaCompactObjects_of_categoricalEquivalences
  , ``HigherToposTheory.CompactlyGeneratedLocalization.kappaCompactMap
  , ``HigherToposTheory.CompactlyGeneratedLocalization.kappaCompactMap_ι
  , ``HigherToposTheory.CompactlyGeneratedLocalization.categoricalEquivalences_kappaCompactMap
  , ``HigherToposTheory.CompactlyGeneratedLocalization.indYonedaToCompact
  , ``HigherToposTheory.CompactlyGeneratedLocalization.indYonedaToCompact_ι
  , ``HigherToposTheory.CompactlyGeneratedLocalization.indYonedaToCompact_eq_printedCompactIndYoneda
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isIdempotentCompletion_indYonedaToCompact
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isEssentiallySmall_and_isIdempotentComplete_kappaCompact
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isKappaClosed_and_preserves_kappaCompactObjectSubcategory
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isKappaClosed_ulift_iff
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesColimitsIndexedBy_isKappaSmall_ulift_iff
  , ``HigherToposTheory.CompactlyGeneratedLocalization.IsIdempotentCompletion.isKappaClosed_and_preserves_of_small
  , ``HigherToposTheory.CompactlyGeneratedLocalization.IsIdempotentCompletion.isKappaClosed_and_preserves
  , ``HigherToposTheory.CompactlyGeneratedLocalization.preservesKappaSmallColimits_comp_iff_of_isIdempotentCompletion
  , ``HigherToposTheory.CompactlyGeneratedLocalization.categoricalEquivalences_fullSubcategory_of_iff
  , ``HigherToposTheory.CompactlyGeneratedLocalization.categoricalEquivalences_preRex_of_isIdempotentCompletion
  , ``HigherToposTheory.CompactlyGeneratedLocalization.isKappaCompactlyGenerated_iff_exists_isKappaClosed_indObjects
  , ``HigherToposTheory.CompactlyGeneratedLocalization.prLKappaRestrict
  , ``HigherToposTheory.CompactlyGeneratedLocalization.prLKappaRestrict_post
  , ``HigherToposTheory.CompactlyGeneratedLocalization.categoricalEquivalences_prLKappaRestrict
  ]
