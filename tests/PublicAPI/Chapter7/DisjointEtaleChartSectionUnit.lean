module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartSectionsFunctor,
   ``chartSectionsLeft,
   ``chartSectionsUnit,
   ``chartSectionsUnit_isUnit,
   ``chartSectionsUnitReadback,
   ``chartPointSectionMate_eq_unit]
