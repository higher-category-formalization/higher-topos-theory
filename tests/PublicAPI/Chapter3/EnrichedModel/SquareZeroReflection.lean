module

import HigherToposTheory

open HigherToposTheory.SquareZeroCofibrancy

example : List Lean.Name := [
  ``degreeZeroProjection,
  ``withTerminalComponent,
  ``degreeZeroProjectionAdjunction,
  ``degreeZeroProjectionMonoidal,
  ``degreeZeroProjectionAdjunction_isQuillenAdjunction,
  ``degreeZeroProjection_weakEquivalenceCriterion,
  ``not_isExcellentModelCategory_of_monoidalLeftQuillenEquivalence]
