module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Reverse HTT 6.1.6.8: Cartesian colimit legs from original sufficiently compact classifiers
example : List Lean.Name := [
  ``HigherToposTheory.relativelyKappaCompactArrows,
  ``HigherToposTheory.isPullbackStableArrowClass_isRelativelyKappaCompact,
  ``HigherToposTheory.isPullbackStableArrowClass_relativelyKappaCompactArrows,
  ``HigherToposTheory.isRelativelyKappaCompact_of_compactEndpoints,
  ``HigherToposTheory.exists_common_relativelyKappaCompact_rank,
  ``HigherToposTheory.exists_cartesianRightCone_of_classifyingObject,
  ``HigherToposTheory.isCartesianTransformation_of_classifyingObject,
  ``HigherToposTheory.isCartesianTransformation_of_sufficientlyCompactClassifiers,
  ``HigherToposTheory.isColimitDiagram_iff_isCartesianTransformation_of_sufficientlyCompactClassifiers,
  ``HigherToposTheory.hasCartesianArrowPushouts_of_sufficientlyCompactClassifiers]
