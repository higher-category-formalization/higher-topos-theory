module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Diagram slice adjunction
example : List Lean.Name := [
  ``DiagramSliceAdjunction.exists_rightAdjoint_postcomposition,
  ``DiagramSliceAdjunction.MixedDiagram.isLeftAdjoint_postcomposition,
  ``DiagramSliceAdjunction.MixedDiagram.isAssociatedRight_pullback,
  ``DiagramSliceAdjunction.PullbackAlong.isAssociatedRight_product]
