module

public import HigherToposTheory.Chapter7.WielandCochainVanishing

/-!
# Positive tensor factorizations of relation cocycles

For HTT Warning 7.2.2.31, a relation cocycle with values in the image of
base pullback is a boundary if it factors through a positive tensor cocycle.
The factorization is a hypothesis on the geometric stage. The argument works
for any target `I` and does not require the base pullback to be injective.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M I T : UnstableModule} (R : Resolution M) {D B : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (hb : ∀ k, B < k → Subsingleton (T.grade k)) (hf : ∀ k, Finite (T.grade k))

include hM hb hf

/-- Postcompose a tensor primitive with the coefficient map. In degree zero
the tensor cocycle itself vanishes. -/
theorem tensor_factor_boundary (s : ℕ) (f : (R.P s).Hom I)
    (i : (positivePolynomialTensor T).Hom I) (g : (R.P s).Hom (positivePolynomialTensor T))
    (hc : R.Cycle s g) (he : ∀ k x, i.map k (g.map k x) = f.map k x) : R.Boundary s f := by
  have hg := R.tensor_boundary hM B s T hb hf g hc
  cases s with
  | zero =>
    intro k x
    rw [← he k x, hg k x, map_zero]
  | succ s =>
    obtain ⟨a, ha⟩ := hg
    refine ⟨BrownGitler.precomp a i, fun k x => ?_⟩
    exact (congrArg (i.map k) (ha k x)).trans (he k x)

/-- For an injective tensor coefficient map, pointwise preimages suffice.
Exact lifting gives compatibility with squares, and injectivity reflects the
cocycle equation. -/
theorem tensor_factor_boundary_of_injective (s : ℕ) (f : (R.P s).Hom I)
    (i : (positivePolynomialTensor T).Hom I) (hi : ∀ k, Function.Injective (i.map k))
    (hc : R.Cycle s f) (he : ∀ k x, ∃ y, i.map k y = f.map k x) : R.Boundary s f := by
  obtain ⟨g, hg⟩ := lift_exact i (quotientMap i) hi (quotientMap_exact i) f
    (fun k x => (quotientMap_exact i k _).mpr (he k x))
  refine tensor_factor_boundary R hM hb hf s f i g ?_ hg
  intro k x
  apply hi k
  rw [hg, hc k x, map_zero]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
