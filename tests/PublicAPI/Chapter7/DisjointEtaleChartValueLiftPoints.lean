module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartValueLiftFunctor, ``chartLiftedPointEquiv,
   ``chartLiftedPointEquiv_comp, ``chartSingularSectionLiftEquiv,
   ``chartSingularSectionLift_coordinate, ``chartSectionMappingComparison_lifted_coordinate]
