module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- The shape of the hypercompletion on truncated coefficients (HTT Example 7.1.6.9(3))
example : List Lean.Name := [
  ``ToposShape.hypercompletionMorphism,
  ``ToposShape.hypercompletionMorphism_pushforward,
  ``ToposShape.hypercompletionMorphism_inverseImage,
  ``ToposShape.isIso_unit_map_pushforward,
  ``ToposShape.exists_restrict_shapeClass_eq_homMk,
  ``ToposShape.isIso_restrict_shapeClass,
  ``ToposShape.restrictProSpaceAlong,
  ``ToposShape.isIso_restrictProSpaceAlong_map_shapeMap,
  ``ToposShape.finitelyTruncatedObjects,
  ``ToposShape.isIso_restrict_truncatedObjects_shapeClass,
  ``ToposShape.isIso_restrict_finitelyTruncatedObjects_shapeClass,
  ``ToposShape.isIso_restrictProSpaceAlong_truncatedObjects_map_shapeMap,
  ``ToposShape.isIso_restrictProSpaceAlong_finitelyTruncatedObjects_map_shapeMap]
