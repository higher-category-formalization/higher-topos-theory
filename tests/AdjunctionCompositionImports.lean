module

import HigherToposTheory.Chapter3.PrescribedMappingSimplexComparison
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter5.AdjunctionComposition

open HigherToposTheory

example : List Lean.Name :=
  [``reverseFromOpposite, ``opEdgeMap_unopEdge, ``oppositeStandardSimplex_involutive,
    ``cartesianMappingSimplexOppositeComparison,
    ``isCovariantMappingSimplexQuasiEquivalence_relativeNerve,
    ``exists_cartesianMappingSimplexQuasiEquivalence_of_prescribedDiagram,
    ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedLeft_of_adjunction,
    ``IsCartesianMappingSimplexQuasiEquivalence.edgeCorrespondence_isAssociatedLeft_iff,
    ``isQuasicategoryLeftAdjoint_comp]
