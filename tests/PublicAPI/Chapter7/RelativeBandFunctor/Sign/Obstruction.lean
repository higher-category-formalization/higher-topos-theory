import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``not_isPreFibered_relativeBandToBase_spaces,
   ``fiberedInGroupoids_fixedBandForget,
   ``isEquivalence_fixedBandToBase]
