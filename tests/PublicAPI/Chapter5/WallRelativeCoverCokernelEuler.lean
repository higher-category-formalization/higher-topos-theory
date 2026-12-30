module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``wallEulerChar_eq_signed_coverCokernel_homology,
   ``normalizedCoverWallObstruction_eq_zero_iff_stablyFree_coverCokernel_homology,
   ``normalizedCoverWallObstruction_eq_zero_iff_stablyFree_mappingCylinderCoverCokernel_homology]
