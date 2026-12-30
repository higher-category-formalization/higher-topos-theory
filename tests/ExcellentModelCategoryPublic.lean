module

import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``walkingIsomorphism_obj_eq, ``walkingIsomorphism_source_ne_target, ``walkingIsomorphism_hom,
    ``walkingIsomorphism_eId, ``walkingIsomorphism_eComp, ``enrichedCofibrations,
    ``weakSaturation_eq_enrichedCofibrations, ``InvertibilityHypothesis,
    ``enrichedInvertibility_iff_invertibilityHypothesis, ``IsExcellentModelCategory,
    ``IsExcellentModelCategory.weakEquivalences_isMonoidal,
    ``IsExcellentModelCategory.exists_generators, ``IsExcellentModelCategory.exists_enrichedModel,
    ``IsExcellentModelCategory.isLocallyFibrant_of_isFibrant,
    ``IsExcellentModelCategory.isEnrichedEquivalence_iff_exists_extension,
    ``IsExcellentModelCategory.isHomotopyLimit_iff_homCones]
