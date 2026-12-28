module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``exists_fixedReplacementUnitFactor, ``exists_fixedReplacementNativeDiagramSquare,
    ``fixedCoefficientReadbackOfNativeDiagramSquare]
