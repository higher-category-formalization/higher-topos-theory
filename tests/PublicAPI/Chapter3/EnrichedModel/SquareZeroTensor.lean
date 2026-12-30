module

import HigherToposTheory

open HigherToposTheory.SquareZero

-- The degree-zero inclusion and projection are both strong monoidal.
example : List Lean.Name := [
  ``fstMonoidal,
  ``degreeZero,
  ``degreeZeroMonoidal]
