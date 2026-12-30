module

import HigherToposTheory

/-!
# Root-import public API check for HTT Remark A.3.3.13

Checks that both `HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan` and
`HigherToposTheory.Appendix.LocallyFibrantHomotopyKanComplete` are re-exported from the
generated `HigherToposTheory` root.
-/

namespace LocallyFibrantHomotopyKanCompletePublicAPITest

example : List Lean.Name :=
  [``HigherToposTheory.EnrichedFunctorCategory.oppositeEnrichedDiagram,
   ``HigherToposTheory.EnrichedFunctorCategory.oppositeEnrichedDiagramMap,
   ``HigherToposTheory.EnrichedFunctorCategory.component_oppositeEnrichedDiagramMap,
   ``HigherToposTheory.EnrichedFunctorCategory.representedKan_originalLeg,
   ``HigherToposTheory.EnrichedFunctorCategory.representedCocone_originalLeg,
   ``HigherToposTheory.EnrichedFunctorCategory.canonicalRepresentedKanMap,
   ``HigherToposTheory.EnrichedFunctorCategory.canonicalRepresentedKanMap_recoversLeg,
   ``HigherToposTheory.EnrichedFunctorCategory.representedKan_replacementLeg,
   ``HigherToposTheory.EnrichedFunctorCategory.representedDiagram_objectwiseFibrant,
   ``HigherToposTheory.EnrichedFunctorCategory.representedOppositeDiagram_objectwiseFibrant,
   ``HigherToposTheory.EnrichedFunctorCategory.representedInjectivelyFibrant,
   ``HigherToposTheory.EnrichedFunctorCategory.IsRepresentedHomotopyRightKan,
   ``HigherToposTheory.EnrichedFunctorCategory.representedHomotopyRightKan_iff_postcompose,
   ``HigherToposTheory.EnrichedFunctorCategory.representedInjectivelyFibrant_iff_of_model_lifting,
   ``HigherToposTheory.EnrichedFunctorCategory.representedHomotopyRightKan_iff_injectiveRealization,
   ``HigherToposTheory.EnrichedFunctorCategory.conicalPointEnrichment,
   ``HigherToposTheory.EnrichedFunctorCategory.conicalIndexToPoint,
   ``HigherToposTheory.EnrichedFunctorCategory.conicalPointDiagram,
   ``HigherToposTheory.EnrichedFunctorCategory.conicalConstantDiagram,
   ``HigherToposTheory.EnrichedFunctorCategory.opposite_conicalConstant,
   ``HigherToposTheory.EnrichedFunctorCategory.oppositeConicalCocone,
   ``HigherToposTheory.EnrichedFunctorCategory.representedConicalCone_leg,
   ``HigherToposTheory.EnrichedFunctorCategory.representedConicalCocone_leg,
   ``HigherToposTheory.EnrichedFunctorCategory.IsRepresentedConicalHomotopyLimit,
   ``HigherToposTheory.EnrichedFunctorCategory.IsRepresentedConicalHomotopyColimit,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isLocallyFibrant_op_iff,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isLocallyFibrant_forgetEnrichment_iff,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.bareEnrichedDiagram,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.bareEnrichedDiagram_obj,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.bareEnrichedDiagram_map,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.representedDiagram_objectwise_isFibrant,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.representedOppositeDiagram_objectwise_isFibrant,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalIndexToPoint_unique,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalPointDiagramMap,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.component_conicalPointDiagramMap,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalPointDiagramFunctor,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalPointDiagramEquiv,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalConstantDiagramMap,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.component_conicalConstantDiagramMap,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalConeEquiv,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.conicalCoconeEquiv,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.canonicalExtensionRightAdjunction_self_isQuillen,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_exists_replacement,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_of_replacements,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_of_hasInjectiveClasses,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_of_iso_left,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_of_iso_right,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_of_iso_id,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.weakEquivalence_pointDiagram_iff,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyLimit_iff_forall_isHomotopyRightKan,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyLimit_iff_exists_replacement,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyLimit_iff_of_replacements,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyLimit_iff_of_iso_vertex,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_opposite_limit,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_forall_isHomotopyRightKan,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_exists_replacement,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_of_replacements,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_of_iso_vertex,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.componentwise_weakEquivalences_iff_isIso,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.representedInjectivelyFibrant_of_weakEquivalences_eq_isomorphisms,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_isIso_canonical,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedHomotopyRightKan_iff_isIso_of_adj,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyLimit_iff_isIso_of_adj,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.isRepresentedConicalHomotopyColimit_iff_isIso_of_adj,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.remark_A_3_3_13_locallyFibrant_homotopyKan_limit_colimit,
   ``HigherToposTheory.LocallyFibrantHomotopyKanComplete.remark_A_3_3_13_bare_locallyFibrant]

end LocallyFibrantHomotopyKanCompletePublicAPITest
