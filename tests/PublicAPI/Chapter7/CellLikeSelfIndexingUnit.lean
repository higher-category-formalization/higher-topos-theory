module

import HigherToposTheory

open HigherToposTheory.CellLikeSelfIndexingUnit

example : List Lean.Name :=
  [ ``sliceUnitAdjunction
  , ``exists_slicePushforward_pullback_unit
  , ``exists_sliceUnit_comparison
  , ``exists_unitIso_of_isToposFiberProduct
  , ``exists_unitIso_comp
  , ``isIso_unit_of_preserved_colimit
  , ``isIso_sliceUnit_of_etale_locally_constant
  , ``exists_sliceUnitIso_of_isToposFiberProduct ]
