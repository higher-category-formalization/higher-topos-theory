module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.IsQuasicategoryLeftAdjoint.exists_leftKanExtension,
   ``HigherToposTheory.AdjunctionUnitTransformation.IsUnit.isLeftKanExtension,
   ``HigherToposTheory.AdjunctionUnitTransformation.leftExtension_target,
   ``HigherToposTheory.AdjunctionUnitTransformation.prismIn_leftExtension_toCylinder]
