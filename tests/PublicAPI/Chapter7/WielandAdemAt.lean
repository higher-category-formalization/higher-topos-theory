module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``SquareAction.AdemAt,
    ``SquareAction.adem_iff_forall,
    ``SquareAction.AdemAt.map,
    ``SquareAction.ademAt_iff_of_injective]
