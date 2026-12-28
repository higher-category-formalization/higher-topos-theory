module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandMapDescent
public import HigherToposTheory.Chapter7.WielandTensorVanishing

/-!
# Degree-zero cocycles with positive polynomial tensor coefficients

For the degree-zero case of [Strom, Theorem 19, p. 185](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15),
exactness lets us apply bounded-source vanishing to the resolved module
even when the first projective is unbounded.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- A degree-zero cocycle descends through the augmentation and hence vanishes.
No bound or finiteness assumption on the coefficient is needed. -/
theorem Resolution.zero_boundary {M T : UnstableModule} (R : Resolution M) {B : ℕ}
    (hb : ∀ k, B < k → Subsingleton (M.grade k))
    (f : (R.P 0).Hom (positivePolynomialTensor T)) (hf : R.Cycle 0 f) :
    R.Boundary 0 f := by
  obtain ⟨g, hg⟩ := descend_exact (R.d 0) R.aug R.at_zero R.onto f hf
  intro k x
  exact (hg k x).symm.trans (map_positivePolynomialTensor_eq_zero hb g k (R.aug.map k x))

end HigherToposTheory.WielandUnstableSquares.TensorResolution
