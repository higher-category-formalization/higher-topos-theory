module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.WielandTower.gemRestrict,
    ``HigherToposTheory.WielandTower.gemRestrict_projection,
    ``HigherToposTheory.WielandTower.gemExtend,
    ``HigherToposTheory.WielandTower.gemExtend_projection_of_mem,
    ``HigherToposTheory.WielandTower.gemExtend_projection_of_not_mem,
    ``HigherToposTheory.WielandTower.gemExtend_restrict]
