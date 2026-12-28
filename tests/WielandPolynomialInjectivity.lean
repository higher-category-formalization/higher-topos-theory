module

import HigherToposTheory.Chapter7.WielandPolynomialInjectivity
import Examples.WielandFiniteExtension

open HigherToposTheory.WielandUnstableSquares

/-- The extension fixes every polynomial basis element on the first summand,
including the degree-zero unit. -/
example : ∃ g : polynomialDouble.Hom polynomialModule,
    ∀ n, g.map n (polynomialInl.map n (monomial n)) = monomial n :=
  let ⟨g, hg⟩ := polynomialModule_injective polynomialModule polynomialDouble
    polynomialInl polynomialInl_injective polynomialId
  ⟨g, fun n => hg n (monomial n)⟩
