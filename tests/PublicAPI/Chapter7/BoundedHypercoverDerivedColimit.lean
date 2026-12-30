module

import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``presheafColimit, ``presheafColimit_adjunction, ``BoundedColimitIdentification,
    ``exists_boundedColimitMate, ``boundedColimitIdentification,
    ``boundedCompletedLeg_isPointwiseUnit]
