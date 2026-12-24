import HigherToposTheory.Chapter7.ClosedComplementSubtopos

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.ClosedComplementSubtopos
open scoped Simplicial

namespace HigherToposTheory.ClosedComplementSubtoposImports

/-- Export inventory for HTT Lemma 7.3.2.5, Definition 7.3.2.6, and Lemma 7.3.2.11. -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn
  , ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn_iff_isLocal_awayClass
  , ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn_iff_exists_originalProductCone
  , ``HigherToposTheory.ClosedComplementSubtopos.isClosedUnderIsomorphisms_isTrivialOn
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_eq_closedComplement
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_quasicategory
  , ``HigherToposTheory.ClosedComplementSubtopos.mem_closedSubtopos_obj_zero_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_inclusion_isFullyFaithful
  , ``HigherToposTheory.ClosedComplementSubtopos.functorOfVertex
  , ``HigherToposTheory.ClosedComplementSubtopos.IsGeometricMorphism
  , ``HigherToposTheory.ClosedComplementSubtopos.geometricMorphisms
  , ``HigherToposTheory.ClosedComplementSubtopos.IsClosedImmersion
  , ``HigherToposTheory.ClosedComplementSubtopos.isClosedImmersion_closedSubtopos_ι
  , ``HigherToposTheory.ClosedComplementSubtopos.awayGenerators_subset_of_edge
  , ``HigherToposTheory.ClosedComplementSubtopos.awayClass_subset_of_edge
  , ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn_of_edge
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_le_of_edge
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_eq_of_iso
  , ``HigherToposTheory.ClosedComplementSubtopos.isLocal_awayClass_of_edge
  , ``HigherToposTheory.ClosedComplementSubtopos.nonempty_iso_of_isTruncatedObject_neg_one
  , ``HigherToposTheory.ClosedComplementSubtopos.SubterminalObject
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalSetoid
  , ``HigherToposTheory.ClosedComplementSubtopos.SubterminalClass
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassMk
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassMk_eq_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassLe
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassLe_mk_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassPartialOrder
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassMk_le_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassOrderIso
  , ``HigherToposTheory.ClosedComplementSubtopos.subterminalClassOrderIso_mk
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposOfSubterminal
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposOfSubterminal_mk
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposOfSubterminal_antitone
  , ``HigherToposTheory.ClosedComplementSubtopos.isClosedImmersion_iff_exists_subterminalClass
  , ``HigherToposTheory.ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_closedUnderLimits
  , ``HigherToposTheory.ClosedComplementSubtopos.isLimitDiagram_of_comp_closedSubtopos_ι
  , ``HigherToposTheory.ClosedComplementSubtopos.isLimitDiagram_comp_closedSubtopos_ι
  , ``HigherToposTheory.ClosedComplementSubtopos.exists_isInfinityLimit_closedSubtopos
  , ``HigherToposTheory.ClosedComplementSubtopos.isLeftExact_closedSubtopos_ι
  , ``HigherToposTheory.ClosedComplementSubtopos.isTrivialOn_iff_of_isEffectiveEpimorphism
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_eq_of_isEffectiveEpimorphism
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtopos_eq_closedSubtoposOfSubterminal_of_isEffectiveEpimorphism
  , ``HigherToposTheory.ClosedComplementSubtopos.isLocal_awayClass_iff_of_isEffectiveEpimorphism
  , ``HigherToposTheory.ClosedComplementSubtopos.range_le_closedSubtopos_iff_isInitial
  , ``HigherToposTheory.ClosedComplementSubtopos.isQuasicategoryLeftAdjoint_lift_closedSubtopos
  , ``HigherToposTheory.ClosedComplementSubtopos.isLeftExact_comp
  , ``HigherToposTheory.ClosedComplementSubtopos.isGeometricMorphism_comp
  , ``HigherToposTheory.ClosedComplementSubtopos.isGeometricMorphism_comp_closedSubtopos_ι_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.functorOfVertex_ihom_map
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposGeometricSubcomplex
  , ``HigherToposTheory.ClosedComplementSubtopos.mem_closedSubtoposGeometricSubcomplex_obj_zero_iff
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposGeometricPostcomp
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposGeometricPostcomp_ι
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposGeometricPostcompIso
  , ``HigherToposTheory.ClosedComplementSubtopos.closedSubtoposGeometricPostcompIso_hom_comp_ι
  ]

end HigherToposTheory.ClosedComplementSubtoposImports
