module

import HigherToposTheory

-- StrictEquivalenceLifts
open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``mapHomToEndpoint,
  ``mapHomToEndpoint_rfl,
  ``HasEquivalenceLifts,
  ``represents_homotopyIso,
  ``lifts_homotopyIso_iff,
  ``isIsofibration_homotopyFunctor_iff_hasEquivalenceLifts,
  ``isLocalFibration_iff_hasEquivalenceLifts,
  ``isLocalFibration_derived_iff,
  ``homotopyCategoryToStrong,
  ``homotopyCategoryToStrong_map_homotopyArrow,
  ``homotopyFunctor_comp_toStrong,
  ``isEnrichedEquivalence_derived_iff,
  ``isLocalFibration_derived_iff_strong,
  ``derivedEnrichedEquivalence_iff,
  ``essSurj_homotopyFunctor_derived_iff,
  ``enrichedWeakEquivalences_iff_derived]
