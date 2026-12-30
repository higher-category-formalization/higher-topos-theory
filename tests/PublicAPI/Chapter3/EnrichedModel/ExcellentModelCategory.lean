module

import HigherToposTheory

-- ExcellentModelCategory
open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``IsExcellentModelCategory.exists_generators,
  ``walkingIsomorphism_source_ne_target,
  ``IsExcellentModelCategory.enrichedModel_isLeftProper,
  ``IsExcellentModelCategory.enrichedModel_enrichedInvertibility,
  ``enrichedCells_rlp_iff]
