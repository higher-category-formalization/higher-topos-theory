module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise`
(pointwise ingredients for HTT Remark 6.2.2.15 and Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``CoveringSievePlus.sieveShape,
  ``CoveringSievePlus.sieveYonedaDiagram,
  ``CoveringSievePlus.sieveRepresentableCocone,
  ``CoveringSievePlus.sieveRepresentableCocone_diagram,
  ``CoveringSievePlus.sieveRepresentableCocone_point,
  ``CoveringSievePlus.sieveRepresentableCocone_isColimit,
  ``CoveringSievePlus.sieveRepresentableCone_isLimit,
  ``CoveringSievePlus.forgetAdjunctionUnit_naturality,
  ``CoveringSievePlus.maximalFiber,
  ``CoveringSievePlus.fiberToCov,
  ``CoveringSievePlus.fiberToCov_covForget,
  ``CoveringSievePlus.coverVertex,
  ``CoveringSievePlus.covForget_coverVertex,
  ``CoveringSievePlus.coverVertex_maximalFiber,
  ``CoveringSievePlus.coverEdge,
  ``CoveringSievePlus.coverEdge_map_covForget,
  ``CoveringSievePlus.kanValue_restrict,
  ``CoveringSievePlus.comparisonEdge,
  ``CoveringSievePlus.PointLiftsAlong,
  ``CoveringSievePlus.CoverPointLifts,
  ``CoveringSievePlus.plusUnitFactors_of_coverPointLifts,
  ``CoveringSievePlus.SievePointwiseFormula,
  ``CoveringSievePlus.PlusPointwiseFormula,
  ``CoveringSievePlus.yonedaClassEquiv_symm_yonedaPoint,
  ``CoveringSievePlus.pointLiftsAlong_of_sievePointwiseFormula,
  ``CoveringSievePlus.coverPointLifts_of_plusPointwiseFormula,
  ``CoveringSievePlus.plusUnitFactors_of_plusPointwiseFormula]
