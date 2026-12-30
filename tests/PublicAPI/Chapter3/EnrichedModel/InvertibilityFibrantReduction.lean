module

import HigherToposTheory

-- InvertibilityFibrantReduction (HTT Remark A.3.2.15)
open HigherToposTheory.EnrichedModel in
example : List Lean.Name := [
  ``point_hom_ext,
  ``selectObject_comp,
  ``weakEquivalence_walkingIsomorphismToPoint,
  ``walkingCylinder,
  ``enrichedCofibrations_endpoints,
  ``walkingCylinder_isGood,
  ``nonempty_leftHomotopy_of_isEnrichedEquivalence,
  ``leftHomotopyRel_of_isEnrichedEquivalence,
  ``walkingCylinderOver,
  ``nonempty_leftHomotopy_over_of_isEnrichedEquivalence]
