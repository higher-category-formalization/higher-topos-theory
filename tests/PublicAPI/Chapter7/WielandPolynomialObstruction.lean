module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``Constraint.polynomialLhs, ``Constraint.polynomialRhs, ``Constraint.holds_iff_polynomial_eq,
    ``polynomial_extension_iff_no_obstruction]
