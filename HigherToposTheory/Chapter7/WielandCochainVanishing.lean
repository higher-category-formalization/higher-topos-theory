module

public import HigherToposTheory.Chapter7.WielandCochainZero
public import HigherToposTheory.Chapter7.WielandCochainShift
public import HigherToposTheory.Chapter7.WielandSingleDegree
public import HigherToposTheory.Chapter7.WielandTensorResolution
import HigherToposTheory.Chapter7.WielandTensorInjectivity

/-!
# Dimension shifting for the positive polynomial tensor

The computation in the proof of Lemma 17(e) and the hypothesis of
[Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15)
place the bounded module in the first argument. Here we keep a projective
resolution of that module fixed and shift the coefficient using a finite
Brown–Gitler embedding. We conclude directly that the cocycles on this
resolution are coboundaries, without a choice of comparison to a derived
functor library.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M : UnstableModule}

/-- The only required injective targets are the positive tensors with the
Brown–Gitler modules in degrees at most the bound on the coefficient. -/
theorem Resolution.tensor_boundary (R : Resolution M) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (B : ℕ)
    (s : ℕ) (T : UnstableModule) (hb : ∀ k, B < k → Subsingleton (T.grade k))
    (hf : ∀ k, Finite (T.grade k)) (f : (R.P s).Hom (positivePolynomialTensor T))
    (hc : R.Cycle s f) : R.Boundary s f := by
  induction s generalizing T with
  | zero => exact R.zero_boundary hM f hc
  | succ s ih =>
    obtain ⟨ι, _, n, _, Q, hQ, hfin, u, v, hu, he, hv⟩ := tensor_resolution_step T B hb hf
    have hprod : InjectiveTarget
        (positivePolynomialTensor (piModule fun a => BrownGitler.representer (n a))) :=
      tensorPi_injective (fun a => BrownGitler.representer (n a))
        (fun a => tensorTarget_injective (n a))
    exact R.shift s u v hu he hv hprod (ih Q hQ hfin) f hc

/-- Specialize to the single-degree coefficient in the obstruction calculation. -/
theorem Resolution.single_boundary (R : Resolution M) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (s t : ℕ)
    (f : (R.P s).Hom (positivePolynomialTensor (single (s + t))))
    (hc : R.Cycle s f) : R.Boundary s f :=
  R.tensor_boundary hM (s + t) s _ (single_above (s + t)) (single_finite (s + t)) f hc

end HigherToposTheory.WielandUnstableSquares.TensorResolution
