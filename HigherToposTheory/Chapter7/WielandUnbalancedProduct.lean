module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupRelative
import HigherToposTheory.Chapter7.WielandUnaryBelow

/-!
# Unary products with a factor below the generator degree

For HTT Warning 7.2.2.31, only bidegree `(n, n)` can contribute a nonzero
product in degree `n + n` on the degree-`n` coordinate.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A factor below degree `n` kills the product in every degree of the other factor. -/
theorem unbalanced_product {n p q : ℕ} (h : p < n ∨ q < n)
    (f : EM n ⟶ EM p) (g : EM n ⟶ EM q)
    (hf : f.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) p)
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) q)
    (hc : (cupKCocycles f g).app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (p + q)) :
    pointRep (zeroVertex (ZMod 2) n) (cupKCocycles f g) hc = 0 := by
  let x := zeroVertex (ZMod 2) n
  apply (pointRep_eq_zero_iff x _ hc).mpr
  rcases h with hp | hq
  · have h₁ := (pointRep_eq_zero_iff x f hf).mp ((unary_below hp).elim _ _)
    have H := cup_relative h₁ (RelCylinder.refl (.ofSimplex x) g)
    rwa [cup_zero_left] at H
  · have h₂ := (pointRep_eq_zero_iff x g hg).mp ((unary_below hq).elim _ _)
    have H := cup_relative (RelCylinder.refl (.ofSimplex x) f) h₂
    rwa [cup_zero_right] at H

end HigherToposTheory.WielandTower
