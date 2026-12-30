module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Pure parameter-free DLO type-space pattern homeomorphism (HTT Example 7.2.4.21)
example : List Lean.Name :=
  [``HigherToposTheory.OrderPatternTypes.Agree,
    ``HigherToposTheory.OrderPatternTypes.Agree.symm,
    ``HigherToposTheory.OrderPatternTypes.agree_iff_lt,
    ``HigherToposTheory.OrderPatternTypes.real_representative,
    ``HigherToposTheory.OrderPatternTypes.Across,
    ``HigherToposTheory.OrderPatternTypes.across_of_extension,
    ``HigherToposTheory.OrderPatternTypes.agree_iff_pattern_eq,
    ``HigherToposTheory.OrderPatternTypes.joint,
    ``HigherToposTheory.OrderPatternTypes.joint_zero,
    ``HigherToposTheory.OrderPatternTypes.agree_snoc,
    ``HigherToposTheory.OrderPatternTypes.forall_snoc,
    ``HigherToposTheory.OrderPatternTypes.continuous_classifier,
    ``HigherToposTheory.OrderPatternTypes.orderTypeHomeomorph,
    ``HigherToposTheory.OrderPatternTypes.orderTypeHomeomorph_apply_pattern,
    ``HigherToposTheory.OrderPatternTypes.receiver_chain_length,
    ``HigherToposTheory.ParameterFreeOrderTypes.dloAcross,
    ``HigherToposTheory.ParameterFreeOrderTypes.bounded_transfer,
    ``HigherToposTheory.ParameterFreeOrderTypes.transfer,
    ``HigherToposTheory.ParameterFreeOrderTypes.DLO,
    ``HigherToposTheory.ParameterFreeOrderTypes.typeOf_eq_iff_agree,
    ``HigherToposTheory.ParameterFreeOrderTypes.Types,
    ``HigherToposTheory.ParameterFreeOrderTypes.realType,
    ``HigherToposTheory.ParameterFreeOrderTypes.realType_surjective,
    ``HigherToposTheory.ParameterFreeOrderTypes.realType_eq_iff,
    ``HigherToposTheory.ParameterFreeOrderTypes.strictTest,
    ``HigherToposTheory.ParameterFreeOrderTypes.mem_strictTest,
    ``HigherToposTheory.ParameterFreeOrderTypes.isDLOmodel,
    ``HigherToposTheory.ParameterFreeOrderTypes.coarse,
    ``HigherToposTheory.ParameterFreeOrderTypes.continuous_realType,
    ``HigherToposTheory.ParameterFreeOrderTypes.isOpen_strictTest,
    ``HigherToposTheory.ParameterFreeOrderTypes.coarseHomeomorph,
    ``HigherToposTheory.ParameterFreeOrderTypes.coarseHomeomorph_apply_pattern,
    ``HigherToposTheory.ParameterFreeOrderTypes.realType_mem_closure_iff,
    ``HigherToposTheory.ParameterFreeOrderTypes.opposedComparisons_not_specialize,
    ``HigherToposTheory.ParameterFreeOrderTypes.uniqueEmptyType,
    ``HigherToposTheory.ParameterFreeOrderTypes.coarse_closed_chains]
