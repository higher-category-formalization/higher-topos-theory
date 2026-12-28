module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``Constraint.SqAtMostOne, ``exists_sq_one_assignment, ``exists_solution_of_sq_at_most_one]
