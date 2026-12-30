module

import HigherToposTheory

open HigherToposTheory.StrictificationCoinducedCover

example : List Lean.Name :=
  [``relative, ``coordinate_over, ``map_coordinate, ``lift_toTarget, ``lift_coordinate,
    ``toTarget_trivialFibration, ``component_isPullback, ``pointwiseLift,
    ``pointwiseLift_toTarget, ``pointwiseLift_coordinate, ``hom_ext,
    ``identityCoordinate_trivialFibration, ``exists_factorSection]
