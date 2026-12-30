module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``GerbeBandDescentData.descendMarking, ``GerbeBandDescentData.map_descendMarking_hom,
   ``GerbeBandDescentData.eq_iff_pullback_after_truncation]
