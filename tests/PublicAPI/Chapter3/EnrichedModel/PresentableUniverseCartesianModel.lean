module

import HigherToposTheory

open HigherToposTheory.PresentableUniverseCartesianModel

example : List Lean.Name :=
  [``mapPushoutProductIso, ``pushoutProductModelAxiom_imageModelStructure,
    ``isLeftQuillenBifunctor_imageModelStructure]
