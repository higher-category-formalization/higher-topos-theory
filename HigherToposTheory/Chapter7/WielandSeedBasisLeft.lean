module

public import HigherToposTheory.Chapter7.WielandSeedCupProduct
import HigherToposTheory.Chapter7.WielandCylinderAdd
import HigherToposTheory.Chapter7.WielandPointedMaps
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Left additivity of the pointed cup product

For the spanning-family test in HTT Warning 7.2.2.31, we can expand a sum
in the first factor while keeping the second pointed class fixed.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open SeedCup SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

private theorem cup_add_left {p q : ℕ} (f f' : X ⟶ EM p) (g : X ⟶ EM q) :
    cupKCocycles (emAdd f f') g = emAdd (cupKCocycles f g) (cupKCocycles f' g) := by
  ext m y
  apply Subtype.ext
  apply Subtype.ext
  exact cupKFun_add_left (p := p) (q := q) (k := 0) (N := p + q) rfl
    (f.app m y).1.1 (f'.app m y).1.1 (g.app m y).1.1

/-- The pointed cup product is additive in its first argument in all degrees. -/
theorem product_add_left {p q : ℕ} (a a' : PointH x p) (b : PointH x q) :
    product (a + a') b = product a b + product a' b := by
  obtain ⟨F, rfl⟩ := a.eq_homotopyClass
  obtain ⟨F', rfl⟩ := a'.eq_homotopyClass
  obtain ⟨G, rfl⟩ := b.eq_homotopyClass
  have hf : F.map.app _ x = zeroVertex (ZMod 2) p := (pointedMapEquiv x _ F).property
  have hf' : F'.map.app _ x = zeroVertex (ZMod 2) p := (pointedMapEquiv x _ F').property
  have hg : G.map.app _ x = zeroVertex (ZMod 2) q := (pointedMapEquiv x _ G).property
  change product (pointRep x F.map hf + pointRep x F'.map hf') (pointRep x G.map hg) =
    product (pointRep x F.map hf) (pointRep x G.map hg) +
      product (pointRep x F'.map hf') (pointRep x G.map hg)
  have hs := emAdd_point hf hf'
  have hc := cup_point x _ _ hf hg
  have hc' := cup_point x _ _ hf' hg
  rw [← pointRep_add x _ hf _ hf' hs, product_rep x _ _ hs hg (cup_point x _ _ hs hg),
    product_rep x _ _ hf hg hc, product_rep x _ _ hf' hg hc',
    ← pointRep_add x _ hc _ hc' (emAdd_point hc hc')]
  congr 1
  exact cup_add_left _ _ _

end HigherToposTheory.WielandTower.SeedBasis
