module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``IsWideNeighborhood,
  ``WideNeighborhoods,
  ``wideNeighborhoodDiagram,
  ``wideNeighborhoodReadback,
  ``isWideNeighborhood_iff_exists_preimage,
  ``isWideNeighborhood_iff_compact_cover,
  ``overconvergent_of_wideNeighborhoodReadback,
  ``wideNeighborhoodReadback_of_overconvergent]
