module

public import HigherToposTheory.Chapter7.WielandExchangeNorm
public import HigherToposTheory.Chapter7.WielandExchangeOrdinary

/-!
# Left translation and the normalized exchange prism

The section and projection of the normalized complex commute with translation.
Thus the ordinary prism's equivariance passes to normalized chains.
-/

public section
open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange

/-- Each component of the normalized prism commutes with left translation. -/
theorem normalized (g : S) (i j : ℕ) :
    (N (L g)).f i ≫ (norm prism).hom i j = (norm prism).hom i j ≫ (N (L g)).f j := by
  let u := (E S).fromNormalizedChainComplex R
  let v := (E S).toNormalizedChainComplex R
  let K := prism.chainComplexMap R
  change (N (L g)).f i ≫ u.f i ≫ K.hom i j ≫ v.f j =
    (u.f i ≫ K.hom i j ≫ v.f j) ≫ (N (L g)).f j
  have hu := HomologicalComplex.congr_hom (section_nat (L g)) i
  have hv := HomologicalComplex.congr_hom
    (toNormalizedChainComplex_normalizedChainComplexMap (L g) R) j
  simp only [HomologicalComplex.comp_f] at hu hv
  dsimp only [u, v, K, N] at *
  rw [← Category.assoc, hu, Category.assoc, ← Category.assoc (chainComplexMap _ _ |>.f i),
    ordinary, Category.assoc, Category.assoc, Category.assoc, hv]

/-- Precomposing an invariant test with the prism gives another invariant test,
so the prism preserves equality modulo left translation. -/
theorem descend {i j : ℕ} {x y : Chain i} (h : orbitEq x y) :
    orbitEq (x ≫ (norm prism).hom i j) (y ≫ (norm prism).hom i j) := by
  intro V q hq
  rw [Category.assoc, Category.assoc]
  apply h
  intro g
  rw [← Category.assoc, normalized, Category.assoc, hq]

end HigherToposTheory.WielandTower.Exchange
