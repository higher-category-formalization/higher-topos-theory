module

import HigherToposTheory

open HigherToposTheory.SpectralQuotientSheafDescent
open HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

example : List Lean.Name := [
  ``saturatedOpenHull,
  ``image_saturatedOpenHull,
  ``isCompact_saturatedOpenHull,
  ``saturatedOpenHull_eq_top_of_preconnectedSpace,
  ``isWideNeighborhood_saturatedOpenHull,
  ``saturatedOpenHullMap,
  ``openChartMap_saturatedOpenHull_comp,
  ``isPullback_saturatedOpenHull,
  ``isProperMap_saturatedOpenHullMap,
  ``saturatedOpenHullDirectImageIso,
  ``isIso_saturatedOpenHullPushPullTransform,
  ``saturatedOpenHull_counit,
  ``isIso_saturatedOpenHull_counit_iff,
  ``isIso_saturatedOpenHullCounit_iff_of_openImageCover,
  ``isProperMap_pointMap,
  ``exists_rationalWidening_eq_saturatedOpenHull,
  ``exists_rationalWidening_trace_eq_saturatedOpenHull,
  ``isOpen_image_iff_exists_rationalWidening_eq_saturation,
  ``isOpen_relativeImage_iff_exists_rationalWidening_trace_eq_saturation]
