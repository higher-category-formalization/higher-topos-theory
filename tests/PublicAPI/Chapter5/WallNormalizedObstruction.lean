module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``normalizedCoverWallObstruction, ``wallEulerChar_eq_normalizedCoverWallObstruction,
    ``normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence,
    ``normalizedCoverWallObstruction_eq_of_geometricWeakEquivalence]
