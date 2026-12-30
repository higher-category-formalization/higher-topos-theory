module

import HigherToposTheory

-- HTT Lemma A.3.5.14 over Kan complexes
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.tensorSwapIso,
    ``HigherToposTheory.EnrichedModel.bifibrantHom_precomp_localization_injective,
    ``HigherToposTheory.EnrichedModel.bifibrantHom_precomp_localization_exists,
    ``HigherToposTheory.EnrichedModel.EvaluationReflectsInverting,
    ``HigherToposTheory.EnrichedModel.exists_chunkEmbedding,
    ``HigherToposTheory.EnrichedModel.essSurj_forgetHo_toEnrichedLocalization,
    ``HigherToposTheory.EnrichedModel.isIso_of_forall_evaluation,
    ``HigherToposTheory.EnrichedModel.evaluationReflectsInverting,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationTest_kan,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap_kan,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationLemma_kan,
    ``HigherToposTheory.EnrichedModel.isCofibrant_walkingArrow_kan,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap_sSet,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationLemma_sSet]
