module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``Assignment, ``Constraint, ``Constraint.add, ``Constraint.smul, ``Constraint.sq,
    ``Constraint.restrict, ``Constraint.Holds, ``FinitelySolvable,
    ``finitelySolvable_iff_exists_extension]
