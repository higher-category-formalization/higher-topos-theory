module

import HigherToposTheory

/-!
# Public API checks for `HigherToposTheory.Chapter6.ArbitrarySiteFlatFunctors`

Verifies that all public declarations of `HigherToposTheory.Chapter6.ArbitrarySiteFlatFunctors`
are re-exported from the root `HigherToposTheory` module.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableFiniteLimits
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableCospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableFiniteLimits.of_areHomotopic
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableCospansAndTerminal.of_areHomotopic
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableFiniteLimits.to_cospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.PreservesRepresentableFiniteLimits.of_isLeftExact
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.preservesRepresentableFiniteLimits_iff_canonicalComparison
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isLeftExact_iff_preservesRepresentableCospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isLeftExact_iff_preservesRepresentableFiniteLimits
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isLeftExact_of_isInfinityTopos_iff_preservesRepresentableCospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isLeftExact_of_isInfinityTopos_iff_preservesRepresentableFiniteLimits
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.IsFlatOnRepresentableCones
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.IsFlatOnRepresentableCospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.areHomotopic_of_yoneda_extensions
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.exists_yoneda_extension
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isFlatOnRepresentableCones_iff_forall_extension
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isFlatOnRepresentableCospansAndTerminal_iff_forall_extension
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.IsFlatOnRepresentableCones.of_areHomotopic
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.IsFlatOnRepresentableCospansAndTerminal.of_areHomotopic
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isFlatOnRepresentableCones_iff_cospansAndTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.mem_essImage_leftExactYonedaRestriction_arbitrarySource_cospan_iff
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.mem_essImage_leftExactYonedaRestriction_arbitrarySource_iff
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_cospan_iff
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.sheafYonedaRestriction_universalProperty_arbitrarySite
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isFlatOnRepresentableCones_and_coveringCondition_yoneda_comp
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.isFlatOnRepresentableCones_iff_isLeftExact_of_admitsFiniteLimits
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.PSh
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.diagram
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weight
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.right
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.leg_w
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weight_map_ι
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.repCocone
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.repIsColimit
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.repIso
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.repIso_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.repNatIso
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.encode
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.decodeCocone
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.decode
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.decode_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.homEquiv
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.adjunction
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.adjunction_encode
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.adjunction_counit_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightPointwiseLan
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightIsLan
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightLan_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightCoconeAt_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightLan_desc_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.termPresheaf
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.termTo
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.termIsTerminal
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.pairRep
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.pairFst
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.pairSnd
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.pairLift
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.pairIsLimit
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.eqRep
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.eqIncl
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.eqCondition
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.eqLift
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.eqIsLimit
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.elements_nonempty
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.elements_cone_objs
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.elements_cone_maps
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.isCofiltered_elements_of_preservesFiniteLimits
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.preservesFiniteLimits_weight
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightLimitIso
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightLimitIso_hom_π
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.weightLimitIso_leg
  , ``HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary.preservesFiniteLimits_weight_iff
  ]
