module

import HigherToposTheory

-- EffectiveEquivalenceRelationsComplete (HTT Example 6.4.3.3)
example : List Lean.Name :=
  [ ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.Related,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_precomp,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.zero,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.one,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.ofIso,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.restrict,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.restrict_leg,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.restrict_id,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.restrict_comp,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.isPullback_restrict,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.HasFiniteChainRepresentations,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.hasFiniteChainRepresentations_iff_ge_two,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.hasFiniteChainRepresentations_of_iso,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.hasFiniteChainRepresentations_of_hasPullbacks,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.canonicalChainRep,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.groupoidSimplicialObjectOfChainRep,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.groupoidSimplicialObjectOfChainRep_map_leg,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.groupoidSimplicialObjectOfChainRep_δ_one,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.groupoidSimplicialObjectOfChainRep_δ_zero,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.isNEfficientGroupoid_one_of_chainRep,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.hasFiniteChainRepresentations_of_isNEfficientGroupoid_one,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.mem_essImage_oneEfficientGroupoidToRelation_iff,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.representableRelationProperty,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RepresentableInternalEquivalenceRelation,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.oneEfficientGroupoidToRepresentableRelation,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.oneEfficientGroupoidToRepresentableRelation_fullyFaithful,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.oneEfficientGroupoidToRepresentableRelation_isEquivalence,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.oneEfficientGroupoidRepresentableEquivalence,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.oneEfficientGroupoidRepresentableNerveComparison,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.isCategoricalEquivalence_oneEfficientGroupoidRepresentableNerveComparison ]
