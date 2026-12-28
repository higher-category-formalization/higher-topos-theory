module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartDirectSectionDiagram, ``chartLiftedSectionDiagram,
   ``chartSectionDiagramObject, ``chartCoherentTargetComparison,
   ``chartCoherentLiftedUnit, ``chartCoherentTargetEvaluation,
   ``chartSingularKanPoint, ``chartCoherentTargetEvaluation_point,
   ``chartCoherentLiftedUnitEvaluation, ``chartCoherentLiftedUnitPoint,
   ``chartCoherentLiftedUnitPoint_evaluation]
