module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name :=
  [``isFullyFaithful_actualSliceOppositeBase,
   ``isFullyFaithful_representableSliceFunctor,
   ``nonempty_iso_representableSliceFunctor_spaceSliceVertex]
