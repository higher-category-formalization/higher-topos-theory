module

public import HigherToposTheory.Chapter7.WielandTensorLeading

/-!
# Bounded sources and positive squares

In the degree-zero obstruction of [Strom, Theorem 19, p. 185](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15),
the bounded module is the source. A nonzero image would admit a positive
square still in the image, contradicting vanishing in all higher degrees.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Descend from the bound on the source. The positive square may depend
on the image of the individual element. -/
theorem map_eq_zero_of_positive_squares {M N : UnstableModule} {B : ℕ}
    (hM : ∀ k, B < k → Subsingleton (M.grade k))
    (hN : ∀ d (y : N.grade d), y ≠ 0 → ∃ i, 0 < i ∧ N.sq i d y ≠ 0)
    (f : M.Hom N) (d : ℕ) (x : M.grade d) : f.map d x = 0 := by
  induction h : B + 1 - d using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases hd : B < d
    · have := hM d hd
      rw [Subsingleton.elim x 0, map_zero]
    by_contra hx
    obtain ⟨i, hi, hsq⟩ := hN d _ hx
    apply hsq
    rw [← f.comm_sq]
    exact ih (B + 1 - (d + i)) (by omega) (d + i) _ rfl

/-- Every morphism from a bounded unstable module to the tensor with the
positive polynomial module vanishes, with no finiteness condition on the grades. -/
theorem map_positivePolynomialTensor_eq_zero {M T : UnstableModule} {B : ℕ}
    (hM : ∀ k, B < k → Subsingleton (M.grade k))
    (f : M.Hom (positivePolynomialTensor T)) (d : ℕ) (x : M.grade d) : f.map d x = 0 :=
  map_eq_zero_of_positive_squares hM (exists_positive_square T) f d x

end HigherToposTheory.WielandUnstableSquares.TensorResolution
