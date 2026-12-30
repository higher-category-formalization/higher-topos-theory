module

import HigherToposTheory

-- The first step of the proof of HTT Lemma A.3.5.14
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.TensorLocalizationTest,
    ``HigherToposTheory.EnrichedModel.isIso_inducedHoFunctor_comp_map_iff,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationTest_iff_of_weakEquivalence,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap_iff,
    ``HigherToposTheory.EnrichedModel.weakEquivalence_tensorLocalizationMap_iff_fibrant,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationLemma_iff]
