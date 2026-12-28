module

public import HigherToposTheory.Chapter7.WielandCylinderUnion
public import HigherToposTheory.Chapter7.WielandDifferenceAxes
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# The translation difference along a cochain contraction

For the relative primitive in HTT Warning 7.2.2.31, contract the cochain
while keeping the translating cocycle fixed.
-/

@[expose] public noncomputable section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The difference stays zero wherever either input vanishes. -/
theorem UniversalPrimitive.difference_fixed {X : SSet.{0}} {n k : ℕ}
    {f : EM (n + 1) ⟶ EM (k + 1)} {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k}
    (hu : UniversalPrimitive f u) (hr : (cocycles (ZMod 2) n).ι ≫ u = coZero k)
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) (A B : X.Subcomplex)
    (hx : A.ι ≫ x = coZero n) (hc : B.ι ≫ c = emZero n) :
    (A ⊔ B).ι ▷ Δ[1] ≫ coDifference u (coPath x) (fst _ _ ≫ c) = coZero k := by
  apply cylinder_union_zero
  · rw [comp_coDifference, coPath_stationary A.ι x hx, hu.difference_left hr]
  · rw [comp_coDifference, whiskerRight_fst_assoc, hc, comp_emZero, coDifference_right]

end HigherToposTheory.WielandTower
