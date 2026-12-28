module

public import HigherToposTheory.Chapter7.WielandTensorExact
public import HigherToposTheory.Chapter7.WielandBrownGitlerEmbedding
public import HigherToposTheory.Chapter7.WielandUnstableQuotient
public import HigherToposTheory.Chapter7.WielandTensorProductMaps

/-!
# A finite Brown–Gitler resolution step for the positive polynomial tensor

The obstruction in [Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15)
has the bounded module in its first argument. For dimension shifting in the second
argument we need an exact sequence whose cokernel is again a tensor with a bounded
module of finite type. The bound on the coefficient degrees does not grow.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open BrownGitler

/-- Extensions into each factor give an extension into the tensor with the product.
The projections detect equality in the target, including for the empty family. -/
theorem tensorPi_injective {ι : Type} (J : ι → UnstableModule)
    (h : ∀ a, ∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ k, Function.Injective (i.map k)) →
      ∀ f : M.Hom (positivePolynomialTensor (J a)),
      ∃ g : N.Hom (positivePolynomialTensor (J a)), ∀ k x, g.map k (i.map k x) = f.map k x)
    (M N : UnstableModule) (i : M.Hom N) (hi : ∀ k, Function.Injective (i.map k))
    (f : M.Hom (positivePolynomialTensor (piModule J))) :
    ∃ g : N.Hom (positivePolynomialTensor (piModule J)),
      ∀ k x, g.map k (i.map k x) = f.map k x := by
  choose g hg using fun a => h a M N i hi (precomp f (tensorMap (piProj J a)))
  obtain ⟨G, hG⟩ := exists_tensorPiLift g
  refine ⟨G, fun k x => tensorPi_ext J k fun a => ?_⟩
  exact (hG a k (i.map k x)).trans (hg a k x)

/-- Tensor a finite Brown–Gitler embedding and its quotient. The quotient has
the same degree bound, so the construction can be iterated. -/
theorem tensor_resolution_step (T : UnstableModule) (B : ℕ)
    (hb : ∀ k, B < k → Subsingleton (T.grade k)) (hf : ∀ k, Finite (T.grade k)) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℕ), (∀ a, n a ≤ B) ∧
      ∃ (Q : UnstableModule), (∀ k, B < k → Subsingleton (Q.grade k)) ∧
        (∀ k, Finite (Q.grade k)) ∧
        ∃ (u : (positivePolynomialTensor T).Hom
            (positivePolynomialTensor (piModule fun a => representer (n a))))
          (v : (positivePolynomialTensor (piModule fun a => representer (n a))).Hom
            (positivePolynomialTensor Q)),
          (∀ k, Function.Injective (u.map k)) ∧
          (∀ k, Function.Exact (u.map k) (v.map k)) ∧
          (∀ k, Function.Surjective (v.map k)) := by
  obtain ⟨ι, hι, n, hn, i, hi⟩ := exists_brownGitler_embedding T B hb hf
  refine ⟨ι, hι, n, hn, coker i, ?_, ?_, tensorMap i, tensorMap (quotientMap i), ?_, ?_, ?_⟩
  · intro k hk
    let : ∀ a, Subsingleton ((representer (n a)).grade k) :=
      fun a => BrownGitler.subsingleton_grade (lt_of_le_of_lt (hn a) hk)
    let : Subsingleton ((piModule fun a => representer (n a)).grade k) :=
      inferInstanceAs (Subsingleton (∀ a, (representer (n a)).grade k))
    exact (quotientMap_surjective i k).subsingleton
  · intro k
    let : ∀ a, Finite ((representer (n a)).grade k) := fun a => BrownGitler.finite_grade (n a) k
    let : Finite ((piModule fun a => representer (n a)).grade k) :=
      inferInstanceAs (Finite (∀ a, (representer (n a)).grade k))
    exact Finite.of_surjective _ (quotientMap_surjective i k)
  · exact tensorMap_injective i hi
  · exact tensorMap_exact i (quotientMap i) (quotientMap_exact i)
  · exact tensorMap_surjective _ (quotientMap_surjective i)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
