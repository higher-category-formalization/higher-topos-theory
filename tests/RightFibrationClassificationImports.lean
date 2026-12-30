module

import HigherToposTheory.Chapter3.RightFibrationClassification

open HigherToposTheory

example : List Lean.Name :=
  [``liftThroughMarkedKanInclusion,
    ``liftThroughMarkedKanInclusion_comp,
    ``kanComplex_ambientOppositeVertex_spaces,
    ``exists_factor_spacesOppositeToAmbient_iff,
    ``ClassifiesCartesianFibration.kanComplex_fiber_iff,
    ``rightFibrations_of_uliftFunctor_map,
    ``ClassifiesCartesianFibration.exists_factor_spaces_of_rightFibrations,
    ``ClassifiesCartesianFibration.rightFibrations_of_spaces,
    ``rightFibrationSpacesDiagram,
    ``rightFibrationAmbientComparison,
    ``rightFibrations_ambientPullback_spaces,
    ``categoricalEquivalences_coherentKanStraighteningUnit_left,
    ``classifiesCartesianFibration_rightFibrationSpacesDiagram,
    ``rightFibrations_iff_exists_spaces_classifier,
    ``rightFibrationClassification_tfae,
    ``CartesianFibrationsAdmitClassifiers,
    ``rightFibrationClassification_tfae_of_classifiers,
    ``cartesianFibrationsAdmitClassifiers,
    ``rightFibrationClassification_tfae_of_isCartesianFibration]
