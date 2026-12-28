module

public import HigherToposTheory.Chapter7.WielandFiniteExtension
public import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# Rank-one injectivity and finite systems of equations

For the Sullivan approach to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the rank-one target is the polynomial unstable module over the field of two elements.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Injectivity of the polynomial unstable module is equivalent to simultaneous
solvability of each finite set of extension equations for every inclusion.
The source and ambient module may both be infinitely generated. -/
theorem polynomialModule_injective_iff_finitelySolvable :
    (∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ n, Function.Injective (i.map n)) →
      ∀ f : M.Hom polynomialModule,
        ∃ g : N.Hom polynomialModule, ∀ n x, g.map n (i.map n x) = f.map n x) ↔
    (∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ n, Function.Injective (i.map n)) →
      ∀ f : M.Hom polynomialModule, FinitelySolvable i f) := by
  let : ∀ n, Finite (polynomialModule.grade n) := fun _ => inferInstanceAs (Finite (ZMod 2))
  simp only [finitelySolvable_iff_exists_extension]

end HigherToposTheory.WielandUnstableSquares
