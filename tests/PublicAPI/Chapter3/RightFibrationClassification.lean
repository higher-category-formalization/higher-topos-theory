module

import HigherToposTheory

-- RightFibrationClassification (HTT Proposition 3.3.2.5)
example : List Lean.Name :=
  [``HigherToposTheory.rightFibrationSpacesDiagram,
    ``HigherToposTheory.classifiesCartesianFibration_rightFibrationSpacesDiagram,
    ``HigherToposTheory.ClassifiesCartesianFibration.exists_factor_spaces_of_rightFibrations,
    ``HigherToposTheory.ClassifiesCartesianFibration.rightFibrations_of_spaces,
    ``HigherToposTheory.rightFibrations_iff_exists_spaces_classifier,
    ``HigherToposTheory.rightFibrationClassification_tfae,
    ``HigherToposTheory.rightFibrationClassification_tfae_of_classifiers,
    ``HigherToposTheory.cartesianFibrationsAdmitClassifiers,
    ``HigherToposTheory.rightFibrationClassification_tfae_of_isCartesianFibration]
