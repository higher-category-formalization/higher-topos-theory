module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

example : List Lean.Name := [
  ``isIso_spaceReadbackCounit_sheafEvaluation_of_readback,
  ``isFullyFaithful_sheafPullback_openChartMap,
  ``spaceRationalTraceCounitComparison_of_coveringDim,
  ``isIso_spaceChartCounit_iff_rationalWideningTraceReadback]
