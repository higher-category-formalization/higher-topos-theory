module

import HigherToposTheory

-- LocalizedHomotopyInverse (toward HTT A.3.6.17)
example : List Lean.Name := [
  ``HigherToposTheory.EnrichedModel.identityCylinderDesc,
  ``HigherToposTheory.EnrichedModel.cylinderEdge_identityCylinderDesc,
  ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.toHoEnrichedCat_map_eq_of_gradedNatTrans,
  ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_comp_toEnrichedLocalization]
