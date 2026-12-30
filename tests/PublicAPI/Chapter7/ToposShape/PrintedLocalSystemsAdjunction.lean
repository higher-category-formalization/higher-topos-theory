module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name :=
  [``areHomotopic_coherentLocalSystems_representableSliceFunctor,
   ``exists_representableSliceArrowFamily_of_classifier,
   ``areHomotopic_coherentLocalSystemsSliceFamily_of_classifier,
   ``nonempty_iso_coherentLocalSystems_printedLimit,
   ``coherentLocalSystems_printedAdjunction]
