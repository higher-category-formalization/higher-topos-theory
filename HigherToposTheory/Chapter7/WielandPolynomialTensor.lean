module

public import HigherToposTheory.Chapter7.WielandCartanPure
public import HigherToposTheory.Chapter7.WielandCartanPositive
import HigherToposTheory.Chapter7.WielandCartanAssembly
import HigherToposTheory.Chapter7.WielandCartanBlockConvolution

/-!
# The polynomial tensor as an unstable module

For the tensor clause of [Strom, Theorem 16](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=13),
the polynomial factor has a single basis monomial in each degree. The other factor
may have arbitrary dimension. Testing a pair of squares on one input summand
and one output functional gives a convolution of two scalar rows. The two
substitutions characterizing the Adem relations are preserved by convolution.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- The Cartan action on the tensor with the polynomial factor satisfies Adem. -/
public theorem tensor_adem (M : UnstableModule) : (tensorAction M.toSquareAction).Adem :=
  tensor_adem_of_blocks M.toSquareAction (blockRow_rel M)

/-- The graded tensor of the rank-one polynomial unstable module with `M`. -/
@[expose] public def polynomialTensor (M : UnstableModule) : UnstableModule :=
  ⟨tensorAction M.toSquareAction, tensor_adem M⟩

/-- The tensor with the positive polynomial factor, obtained by deleting the
constant summand. Its inclusion and projection commute with every square. -/
@[expose] public def positivePolynomialTensor (M : UnstableModule) : UnstableModule :=
  positiveTensorModule M.toSquareAction (tensor_adem M)

end HigherToposTheory.WielandUnstableSquares
