module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``IsTruncatedObject.uliftFunctor,
    ``isTruncatedObject_value_printedYonedaVertex,
    ``isKappaFiltered_printedYonedaDensityIndex_iff,
    ``isTruncatedObject_colimitConeApex_printedPresheaves,
    ``IsKappaFiltered.isFiltered,
    ``IsIndObject.isTruncatedObject,
    ``IsIndObject.isTruncatedObject_value,
    ``isHomotopyTruncated_rightMappingSpace_indObjects,
    ``IsIndObject.isTruncatedObject_value_of_nCategory,
    ``exists_isNCategory_isCategoricalEquivalence_indObjects]
