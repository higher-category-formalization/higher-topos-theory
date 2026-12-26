module

import HigherToposTheory

open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``isLocalFibration_of_bergner_fibration,
  ``bergner_fibration_iff_isLocalFibration,
  ``bergner_isFibrant_iff_isLocallyFibrant]
