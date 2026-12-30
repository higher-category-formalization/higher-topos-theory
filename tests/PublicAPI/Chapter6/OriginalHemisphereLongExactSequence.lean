module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Long exact homotopy sequence: the strict Kan model and the reduction lemmas
-- (HTT Remark 6.5.1.5; exactness of pointed sets)
example : List Lean.Name := [
  ``RelativeHomotopyBoundary.strictKan_longExactSequence,
  ``RelativeHomotopyBoundary.leftFibrations_of_fibration,
  ``RelativeHomotopyBoundary.PointedVertex,
  ``RelativeHomotopyBoundary.PointedMorphism,
  ``RelativeHomotopyBoundary.KernelSquare,
  ``RelativeHomotopyBoundary.IsExactPointedPair,
  ``RelativeHomotopyBoundary.IsExactPointedPair.map,
  ``RelativeHomotopyBoundary.PointSurjective,
  ``RelativeHomotopyBoundary.pointSurjective_spacesEdge_iff,
  ``RelativeHomotopyBoundary.isIso_spaces_of_isMonomorphism_of_pointSurjective,
  ``RelativeHomotopyBoundary.isEffectiveEpimorphism_spaces_of_pointSurjective,
  ``RelativeHomotopyBoundary.isEffectiveEpimorphism_functorSpaces_iff,
  ``RelativeHomotopyBoundary.isEffectiveEpimorphism_functorSpaces_of_pointSurjective,
  ``RelativeHomotopyBoundary.isExactPointedPair_functorSpaces_of_pointwise,
  ``RelativeHomotopyBoundary.isExactPointedPair_functorSpaces_of_pointwise_pointSurjective,
  ``RelativeHomotopyBoundary.IsExactPointedPair.evalAtVertex_spaces,
  ``RelativeHomotopyBoundary.isExactPointedPair_presheafAmbient_iff,
  ``RelativeHomotopyBoundary.isExactPointedPair_presheafAmbient_of_pointwise_pointSurjective,
  ``RelativeHomotopyBoundary.isExactPointedPair_pointSlice_iff_map_projection,
  ``RelativeHomotopyBoundary.IsExactPointedPair.of_equivalenceCylinder,
  ``RelativeHomotopyBoundary.isExactPointedPair_of_leftExactLocalization,
  ``RelativeHomotopyBoundary.isExactPointedPair_pointSlice_of_leftExactLocalization,
  ``RelativeHomotopyBoundary.isExactPointedPair_of_presheafLocalization_pointwise,
  ``RelativeHomotopyBoundary.IsExactPointedPair.isTruncatedObject_neg_two_of_ends,
  ``RelativeHomotopyBoundary.isTruncatedObject_neg_two_of_leftExactLocalization,
  ``RelativeHomotopyBoundary.SphereTruncation.hasTrivialHomotopyGroup_of_exact_ends]
