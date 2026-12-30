module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``relativeBandSliceMap, ``isIso_relativeBandSliceMap, ``relativeBandMapOfEdge,
    ``relativeBandToBase_obj, ``relativeBandToBase_map_relativeBandMapOfEdge, ``relativeBandMapOfEdge_id,
    ``relativeBandMapOfEdge_comp, ``relativeBandHomotopyFunctor,
    ``relativeBandHomotopyFunctor_obj, ``relativeBandHomotopyFunctor_map,
    ``relativeBandFunctor, ``functorOfMapToNerve_relativeBandFunctor,
    ``bandedGerbes, ``isRightFibration_bandedGerbes]
