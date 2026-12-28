module

import Examples.WielandFiniteExtension

open HigherToposTheory.WielandUnstableSquares

example : List Lean.Name :=
  [``polynomial_extension_criterion, ``polynomial_split_finitelySolvable,
   ``polynomialDouble, ``polynomialInl, ``polynomialFst, ``polynomialId,
   ``polynomialInl_injective, ``polynomialInl_not_surjective,
   ``polynomial_split_extension, ``weakObstruction, ``weakObstruction_unsatisfiable,
   ``weak_extension_failure]
