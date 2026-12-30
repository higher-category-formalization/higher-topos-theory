module

import HigherToposTheory

open HigherToposTheory.CalibratedValuativeQuotient.CalibrationData

example : List Lean.Name := [
  ``pointMap_fiber_generic,
  ``hasTrivialSheafShape_pointMap_fiber,
  ``isToposCellLike_pointMap,
  ``isFullyFaithful_sheafPullback_pointMap,
  ``isIso_pointMap_counit_iff_mem_essImage]
