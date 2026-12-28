module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``pointedPresheafDiagonalTotalMap,
  ``isPullback_pointedPresheafDiagonalTotalMap,
  ``pointedPresheafDiagonalFiberIso,
  ``pointedPresheafDiagonalFiberIso_hom_fst,
  ``pointedPresheafDiagonalFiberIso_hom_snd,
  ``presheafDiagonal_vertex,
  ``isQuasicategoryLeftAdjoint_localizedRelativeColimitApex
]
