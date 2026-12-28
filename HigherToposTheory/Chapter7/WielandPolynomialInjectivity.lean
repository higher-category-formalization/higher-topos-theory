module

public import HigherToposTheory.Chapter7.WielandWindowExtension
import HigherToposTheory.Chapter7.WielandInverseNormalization
import HigherToposTheory.Chapter7.WielandInverseSpan
import HigherToposTheory.Chapter7.WielandTupleAdem
import HigherToposTheory.Chapter7.WielandWordTransfer

/-!
# Injectivity of the rank-one polynomial unstable module

This is the algebraic extension step in the prime-two Sullivan approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754).

For degrees through `B`, the inverse total square gives operations with common
target degree `2 ^ B`. To test their compatibility with a square, evaluate the
difference on the product of distinct degree-one variables. The triangular
word test transfers the resulting identity to every unstable module.
The finite extension criterion then gives a single extension in all degrees.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem inverse_compatible {B n k : ℕ} (hb : n + k ≤ B)
    (M : UnstableModule) (x : M.grade n) :
    inverseOp (2 ^ B) (n + k) M (M.sq k n x) =
      (n.choose k : ZMod 2) • inverseOp (2 ^ B) n M x := by
  let S := Submodule.span (ZMod 2) (Set.range (word n (2 ^ B)))
  have h := S.sub_mem (inverseOp_comp_sq_mem_word_span (2 ^ B) n k)
    (S.smul_mem (n.choose k : ZMod 2) (inverseOp_mem_word_span (2 ^ B) n))
  have e := eq_zero_of_word_test (tuple_adem n) h (by
    simpa only [Pi.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Pi.smul_apply, LinearMap.smul_apply, sub_eq_zero] using
      inverse_tuple_sq (k := k) (B := B) (tuple_adem n) hb)
  exact sub_eq_zero.mp (congrArg (fun t : Operations n (2 ^ B) => t M x) e)

/-- Every morphism to the polynomial unstable module extends across any
degreewise injection of unstable modules. Both modules may be infinitely generated. -/
public theorem polynomialModule_injective :
    ∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ n, Function.Injective (i.map n)) →
      ∀ f : M.Hom polynomialModule,
        ∃ g : N.Hom polynomialModule, ∀ n x, g.map n (i.map n x) = f.map n x := by
  apply polynomial_injective_of_windows
  intro B _
  exact ⟨{
    op := fun M n => inverseOp (2 ^ B) n M
    natural := fun f n x => inverse_natural (2 ^ B) f n x
    normalized := fun n hn hb => inverse_polynomial (tuple_adem n) hn hb
    compatible := fun M _ _ _ hb => inverse_compatible hb M
  }⟩

end HigherToposTheory.WielandUnstableSquares
