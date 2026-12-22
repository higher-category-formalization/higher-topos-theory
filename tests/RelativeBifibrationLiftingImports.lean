module

import HigherToposTheory.Chapter2.RelativeBifibrationLifting

/-!
Import and exposure check for HTT Lemma 2.4.7.8 and Proposition 2.4.7.9.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``IsBifibration.isEquivalenceCylinder,
  ``hasSimplicialHomotopyInverse_bifibrationVertexFiberMap_iff,
  ``exists_bifibration_relativeHomotopyExtension,
  ``exists_deformationRetraction_of_bifibration_vertexFibers,
  ``exists_retraction_of_bifibration_vertexFibers]
