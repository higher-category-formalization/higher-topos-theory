module

import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalizationEquivalence

open HigherToposTheory.EnrichedModel

example : List Lean.Name :=
  [``toHoEnrichedCat_map_eq_of_trivialFibration, ``exists_toHoEnrichedCat_map_eq,
    ``enrichedLocalization_obj_induction, ``IsEnrichedEquivalence.weakEquivalence_postcomp,
    ``IsExcellentModelCategory.hasCoproducts_enrichedCat,
    ``IsExcellentModelCategory.weakEquivalence_cylinderLocalization,
    ``IsExcellentModelCategory.toHoEnrichedCat_map_cylinderRetraction]
