module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``relativeDiagramCoreProductMap_fiber_weakEquivalence,
  ``hasSimplicialHomotopyInverseOver_relativeDiagramCoreProductMap,
  ``pointedPresheafDiagonalRelativeCoreMap_fiber_weakEquivalence,
  ``hasSimplicialHomotopyInverseOver_pointedPresheafDiagonalRelativeCoreMap
]
