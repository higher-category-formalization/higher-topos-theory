module

import HigherToposTheory

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``isCocartesianFibration_projection, ``endpointAmbientSource, ``transport_ambientSource,
    ``isColimitDiagram_strictFiber_iff, ``admitsSmallFilteredFiberColimits_projection_of_markedColimits,
    ``preservesSmallFilteredFiberColimits_projection_of_markedColimits,
    ``degreewiseSmall_functorSimplicialSet, ``smallModel_functorSimplicialSet]
