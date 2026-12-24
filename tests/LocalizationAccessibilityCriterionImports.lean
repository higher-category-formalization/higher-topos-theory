module

import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

open HigherToposTheory

-- HTT Proposition 5.5.4.2
example : List Lean.Name :=
  [``IsLocalizationEndofunctor.isLocal_invertedArrows_iff,
   ``IsLocalizationEndofunctor.isLocalEquivalence_invertedArrows_iff,
   ``IsLocalizationEndofunctor.isLocalEquivalence_iff_mem_invertedArrows,
   ``IsLocalizationEndofunctor.exists_isKappaContinuousOfSize_iff,
   ``IsQuasicategoryLeftAdjoint.exists_isKappaContinuousOfSize_comp_iff,
   ``LocalizationLeftAdjoints.isLocal_iff_isLocal_range,
   ``exists_small_family_isLocal_iff_of_reflective]
