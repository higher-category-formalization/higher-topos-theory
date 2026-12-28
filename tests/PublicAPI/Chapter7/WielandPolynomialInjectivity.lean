module

import HigherToposTheory

open HigherToposTheory.WielandUnstableSquares

example (M N : UnstableModule) (i : M.Hom N) (hi : ∀ n, Function.Injective (i.map n))
    (f : M.Hom polynomialModule) :
    ∃ g : N.Hom polynomialModule, ∀ n x, g.map n (i.map n x) = f.map n x :=
  polynomialModule_injective M N i hi f
