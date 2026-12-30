module

import HigherToposTheory

open HigherToposTheory

-- Slice-pullback banding transport and arrow-square invariance of inducedSliceEndOfBanding
example : List Lean.Name := [
  ``BandedGerbeArrowInvariance.canonicalSphereHomotopyGroupTotalMap_comp,
  ``BandedGerbeArrowInvariance.slicePullbackArrowEdge,
  ``BandedGerbeArrowInvariance.exists_slicePullback_homotopy_of_compStruct,
  ``BandedGerbeArrowInvariance.gerbeBanding_slicePullback,
  ``BandedGerbeArrowInvariance.inducedSliceEndOfBanding_eq_of_arrowComp_eq
]
