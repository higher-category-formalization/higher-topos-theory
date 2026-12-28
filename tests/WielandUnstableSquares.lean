module

import HigherToposTheory.Chapter7.WielandUnstableSquares

open HigherToposTheory.WielandUnstableSquares

-- The upper endpoint j = 1 supplies the only nonzero coefficient here.
example (M : UnstableModule) (n : ℕ) (y : M.grade n) :
    M.sq 2 (n + 2) (M.sq 2 n y) = M.sq 3 (n + 1) (M.sq 1 n y) := by
  simpa [Fin.sum_univ_succ, Nat.choose, SquareAction.composite] using
    M.adem 2 2 (by decide) n y
