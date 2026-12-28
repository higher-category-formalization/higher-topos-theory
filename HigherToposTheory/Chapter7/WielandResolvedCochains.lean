module

public import HigherToposTheory.Chapter7.WielandProjectiveResolution
public import HigherToposTheory.Chapter7.WielandCochainVanishing

/-!
# Vanishing on the free resolution

The algebraic obstruction calculation toward [Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15)
for HTT Warning 7.2.2.31 now needs only the bounded source and coefficient
data. We construct the resolution of the first argument here. The comparison
with a topological tower is a separate question.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The free resolution of any bounded unstable module has vanishing
cochain obstructions for every bounded finite-type coefficient. -/
theorem resolved_tensor_boundary (M : UnstableModule) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (B s : ℕ) (T : UnstableModule)
    (hb : ∀ k, B < k → Subsingleton (T.grade k)) (hf : ∀ k, Finite (T.grade k))
    (f : ((projectiveResolution M).P s).Hom (positivePolynomialTensor T))
    (hc : (projectiveResolution M).Cycle s f) :
    (projectiveResolution M).Boundary s f :=
  (projectiveResolution M).tensor_boundary hM B s T hb hf f hc

/-- The single-degree coefficient for the shifted polynomial obstruction. -/
theorem resolved_single_boundary (M : UnstableModule) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (s t : ℕ)
    (f : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t))))
    (hc : (projectiveResolution M).Cycle s f) :
    (projectiveResolution M).Boundary s f :=
  (projectiveResolution M).single_boundary hM s t f hc

end HigherToposTheory.WielandUnstableSquares.TensorResolution
