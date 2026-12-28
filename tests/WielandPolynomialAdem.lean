module

import HigherToposTheory.Chapter7.WielandPolynomialSquares

open HigherToposTheory.WielandUnstableSquares

-- At a = 0 the sum has one term, even for a variable right index.
example (b n : ℕ) (hb : 0 < b) (y : polynomial.grade n) :
    polynomial.sq 0 (n + b) (polynomial.sq b n y) = polynomial.sq b n y := by
  rw [polynomial_adem 0 b (by omega)]
  simp
  unfold SquareAction.composite
  simp [SquareAction.sq_zero]

-- For (2,3) the j = 1 endpoint contributes t⁸, while j = 0 vanishes.
example : polynomialModule.sq 2 6 (polynomialModule.sq 3 3 (monomial 3)) = monomial 8 := by
  have h := polynomialModule.adem 2 3 (by decide) 3 (monomial 3)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ] at h
  rw [h]
  change (↑(Nat.choose 2 2) : ZMod 2) • polynomial.sq 5 3 (polynomial.sq 0 3 (monomial 3)) +
    (↑(Nat.choose 1 0) : ZMod 2) • polynomial.sq 4 4 (polynomial.sq 1 3 (monomial 3)) = _
  rw [polynomial.sq_zero, sq_monomial, sq_monomial,
    show (↑(Nat.choose 3 1) : ZMod 2) = 1 by decide, one_smul, sq_monomial]
  simp [Nat.choose_eq_zero_of_lt (show 3 < 5 by decide)]
