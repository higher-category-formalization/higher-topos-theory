module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Fat diagram slice adjunction
example : List Lean.Name := [
  ``DiagramSliceAdjunction.exists_rightAdjoint_fatPostcomposition,
  ``DiagramSliceAdjunction.MixedDiagram.isLeftAdjoint_fatPostcomposition,
  ``DiagramSliceAdjunction.FatPostcomposition.comparison,
  ``DiagramSliceAdjunction.FatPostcomposition.areHomotopic_functor,
  ``DiagramSliceAdjunction.exists_fatPostcomposition,
  ``DiagramSliceAdjunction.PullbackAlong.exists_fatPullbackAlong,
  ``DiagramSliceAdjunction.FatPullbackAlong.comparison_apex,
  ``DiagramSliceAdjunction.FatPullbackAlong.areHomotopic_functor,
  ``DiagramSliceAdjunction.exists_fatExtension]
