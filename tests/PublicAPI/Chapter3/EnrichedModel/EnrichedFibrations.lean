module

import HigherToposTheory

-- EnrichedFibrations
open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``IsExcellentModelCategory.isFibrant_iff_isLocallyFibrant,
  ``IsExcellentModelCategory.isFibrant_of_isLocallyFibrant,
  ``IsExcellentModelCategory.fibration_iff_isLocalFibration]
