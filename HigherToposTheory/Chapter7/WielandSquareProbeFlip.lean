module

public import HigherToposTheory.Chapter7.WielandSquareProbePaths

/-!
# Pairing faces of the six (2,2)-shuffles

Swapping two different consecutive steps changes only the intermediate
vertex. Deleting that vertex gives the same face of the product simplex.
-/

public section

namespace HigherToposTheory.WielandTower.SquareProbe

/-- Swap the steps on either side of the deleted vertex. Endpoints and
pairs of equal steps are fixed. The paths are numbered in the order
XXYY, XYXY, XYYX, YXXY, YXYX, YYXX. -/
@[expose] def flip (i : Fin 6 × Fin 5) : Fin 6 × Fin 5 :=
  match i.2.val, i.1.val with
  | 1, 1 => (3, 1)
  | 1, 3 => (1, 1)
  | 1, 2 => (4, 1)
  | 1, 4 => (2, 1)
  | 2, 0 => (1, 2)
  | 2, 1 => (0, 2)
  | 2, 4 => (5, 2)
  | 2, 5 => (4, 2)
  | 3, 1 => (2, 3)
  | 3, 2 => (1, 3)
  | 3, 3 => (4, 3)
  | 3, 4 => (3, 3)
  | _, _ => i

end HigherToposTheory.WielandTower.SquareProbe
