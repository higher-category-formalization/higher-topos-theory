module

import HigherToposTheory

-- Localization and the tensor product of enriched categories (HTT Lemma A.3.5.14)
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.tensorObj,
    ``HigherToposTheory.EnrichedModel.tensorMap,
    ``HigherToposTheory.EnrichedModel.tensorInl,
    ``HigherToposTheory.EnrichedModel.tensorInl_tensorMap,
    ``HigherToposTheory.EnrichedModel.tensorFamily,
    ``HigherToposTheory.EnrichedModel.tensorLocalizationMap,
    ``HigherToposTheory.EnrichedModel.toEnrichedLocalization_tensorLocalizationMap,
    ``HigherToposTheory.EnrichedModel.TensorLocalizationLemma]
