module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartSectionAdjunction,
   ``chartPointSectionMate,
   ``chartSectionCoordinate,
   ``chartPointSectionMate_coordinate,
   ``chartSectionProjection,
   ``chartSectionCoordinate_eq_comp,
   ``chartDiscreteSectionMate,
   ``chartDiscreteSectionMate_coordinate]
