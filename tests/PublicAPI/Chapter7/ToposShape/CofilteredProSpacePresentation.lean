module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name :=
  [``CofilteredProSpacePresentation, ``CofilteredProSpacePresentation.cone_base,
    ``CofilteredProSpacePresentation.cone_apex, ``CofilteredProSpacePresentation.isLimit,
    ``exists_cofilteredProSpacePresentation, ``cofilteredProSpacePresentation]
