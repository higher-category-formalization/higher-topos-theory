module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``HasEssentiallyCardinalSmallComponents, ``HasEssentiallyCardinalSmallFibers,
   ``kanComponent, ``replacementFiber, ``CechTruncation.degreeEdge,
   ``CechTruncation.degreeEdge_edge,
   ``IsEssentiallyCardinalSmallSpace.hasCardinalLT_π₀,
   ``hasEssentiallyCardinalSmallFibers_iff, ``hasEssentiallyCardinalSmallFibers_iff_exists,
   ``hasEssentiallyCardinalSmallComponents_of_vertexEquiv_eq_discreteKan,
   ``hasEssentiallyCardinalSmallFibers_colimitConeLeg,
   ``hasEssentiallyCardinalSmallComponents_colimitConeApex,
   ``hasEssentiallyCardinalSmallFibers_geometricRealization,
   ``IsGeometricRealization.hasEssentiallyCardinalSmallFibers]
