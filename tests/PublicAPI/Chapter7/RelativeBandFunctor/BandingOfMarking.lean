module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``GerbeBandDescentData.bandingOfMarking,
   ``GerbeBandDescentData.bandingOfMarking_piData,
   ``GerbeBandDescentData.markingOfBanding_bandingOfMarking]
