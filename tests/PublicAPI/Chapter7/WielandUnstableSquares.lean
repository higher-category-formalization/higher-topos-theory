module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``SquareAction, ``SquareAction.sq, ``SquareAction.sq_zero, ``SquareAction.unstable,
    ``SquareAction.Hom, ``SquareAction.Hom.map, ``SquareAction.Hom.comm_sq,
    ``SquareAction.composite, ``SquareAction.Adem, ``SquareAction.Adem.sq_one_sq_one,
    ``UnstableModule, ``UnstableModule.adem, ``UnstableModule.Hom]
