module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

example : List Lean.Name := [
  ``SharedSmallCore.preservesLimitsOfSize,
  ``SharedSmallCore.imageModelStructure_pi_map_cofibration,
  ``SharedSmallCore.imageModelStructure_cofibrations_eq_monomorphisms,
  ``SharedSmallCore.imageModelStructure_cofibrations_isStableUnderProducts_of_monomorphisms,
  ``SharedSmallCore.imageModelStructure_cofibrations_eq_top,
  ``SharedSmallCore.imageModelStructure_cofibrations_isStableUnderProducts_of_all
]
