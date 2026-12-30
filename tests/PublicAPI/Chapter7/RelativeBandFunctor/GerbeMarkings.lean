module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``sliceRightAdjointConstantIso, ``sliceRightAdjointConstantIso_hom_projection,
   ``isMonHom_sliceRightAdjointConstantIso, ``GerbeBandDescentData.markingOfBanding,
    ``GerbeBandDescentData.markingOfBanding_pullback]
