module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent in
example : List Lean.Name := [
  ``wideReadbackLiftIndex,
  ``wideReadbackLiftOpens,
  ``spaceWideNeighborhoodIndexCone,
  ``spaceWideNeighborhoodReadback,
  ``spaceWideNeighborhoodReadback_apex,
  ``spaceWideNeighborhoodReadback_stage,
  ``isCofinal_wideNeighborhoodTrace,
  ``RankOneImageNeighborhoods,
  ``wideNeighborhoodPreimage,
  ``isCofinal_wideNeighborhoodPreimage,
  ``spaceDirectImageReadback,
  ``spaceDirectImageReadback_base,
  ``spaceDirectImageReadback_stage,
  ``isColimitDiagram_spaceDirectImageReadback_iff,
  ``spaceDirectImageReadback_iff_of_iso,
  ``spaceReadbackInverseImage,
  ``spaceReadbackDirectImage,
  ``spaceDirectImageReadback_of_isIso_counit,
  ``spaceChartRestriction,
  ``spaceChartWideReadback,
  ``spaceChartWideReadback_trace_stage]

open HigherToposTheory.CalibratedValuativeQuotient.CalibrationData in
example : List Lean.Name := [
  ``isCofinal_rationalWideningInclusion,
  ``spaceRationalWideningTraceReadback,
  ``isColimitDiagram_spaceRationalWideningTraceReadback_iff,
  ``isColimitDiagram_spaceRationalWideningTraceReadback_iff_directImage]
