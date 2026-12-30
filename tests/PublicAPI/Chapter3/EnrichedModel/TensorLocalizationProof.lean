module

import HigherToposTheory

-- HTT Lemma A.3.5.14
example : List Lean.Name := [
  ``HigherToposTheory.EnrichedModel.tensorμ_braiding,
  ``HigherToposTheory.EnrichedModel.tensorSwap,
  ``HigherToposTheory.EnrichedModel.tensorSwapIso,
  ``HigherToposTheory.EnrichedModel.tensorMap_tensorSwap,
  ``HigherToposTheory.EnrichedModel.productSlice,
  ``HigherToposTheory.EnrichedModel.productSlice_tensorSwapInv,
  ``HigherToposTheory.EnrichedModel.fullSub,
  ``HigherToposTheory.EnrichedModel.essSurj_forgetHo_toEnrichedLocalization,
  ``HigherToposTheory.EnrichedModel.essSurj_forgetHo_tensorMap,
  ``HigherToposTheory.EnrichedModel.isIso_localizedClassifiedEdge_iff,
  ``HigherToposTheory.EnrichedModel.isCofibrant_walkingArrow,
  ``HigherToposTheory.EnrichedModel.chunkHom_rel_equivalence,
  ``HigherToposTheory.EnrichedModel.ChunkHom.Inverts,
  ``HigherToposTheory.EnrichedModel.bifibrantHom_precomp_localization_injective,
  ``HigherToposTheory.EnrichedModel.bifibrantHom_precomp_localization_exists,
  ``HigherToposTheory.EnrichedModel.exists_chunkEmbedding,
  ``HigherToposTheory.EnrichedModel.productSlice_tensorLeftHom,
  ``HigherToposTheory.EnrichedModel.isIso_of_forall_evaluation,
  ``HigherToposTheory.EnrichedModel.EvaluationReflectsInverting,
  ``HigherToposTheory.EnrichedModel.evaluationReflectsInverting,
  ``HigherToposTheory.EnrichedModel.exists_comp_eq_of_precomp,
  ``HigherToposTheory.EnrichedModel.tensorLocalizationTest_excellent,
  ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap_excellent,
  ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap,
  ``HigherToposTheory.EnrichedModel.tensorLocalizationLemma
]
