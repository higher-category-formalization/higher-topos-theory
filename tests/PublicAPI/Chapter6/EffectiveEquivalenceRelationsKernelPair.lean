module

import HigherToposTheory

-- EffectiveEquivalenceRelationsKernelPair (HTT Example 6.4.3.3)
example : List Lean.Name :=
  [ ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_refl,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_symm,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_trans,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_of_forall_related,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.kernelPairRelation,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.related_kernelPairRelation_iff,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.ofKernelPairEdge,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.ofKernelPairEdge_fst,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.ofKernelPair,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.exists_isKernelPair_fst,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.RelationChainRep.hasPullback_fst,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.hasFiniteChainRepresentations_of_forall_hasPullback_fst,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.forall_hasFiniteChainRepresentations_iff_forall_hasPullback_fst,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.forall_hasFiniteChainRepresentations_iff_forall_nonempty_relationChainRep_three,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.essSurj_oneEfficientGroupoidToRelation_iff,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.isEquivalence_oneEfficientGroupoidToRelation_iff,
    ``HigherToposTheory.EffectiveEquivalenceRelationsComplete.isCategoricalEquivalence_oneEfficientGroupoidNerveComparison_iff ]
