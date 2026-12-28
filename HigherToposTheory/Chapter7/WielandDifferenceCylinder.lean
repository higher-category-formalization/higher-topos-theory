module

public import HigherToposTheory.Chapter7.WielandDifferenceClosed
public import HigherToposTheory.Chapter7.WielandDifferenceFixed
public import HigherToposTheory.Chapter7.WielandEndpointCycle
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# A relative cylinder for the translated difference

Contract the cochain while keeping the translating cocycle constant.
Closedness along the entire path lifts the contraction to the cocycle space.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The translated difference is nullhomotopic relative to the union of the
subcomplexes where the cochain and the translating cocycle respectively vanish. -/
theorem UniversalPrimitive.difference_cylinder {X : SSet.{0}} {n k : ℕ}
    {f : EM (n + 1) ⟶ EM (k + 1)} {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k}
    (hu : UniversalPrimitive f u) (hr : (cocycles (ZMod 2) n).ι ≫ u = coZero k)
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) (A B : X.Subcomplex)
    (hx : A.ι ≫ x = coZero n) (hc : B.ι ≫ c = emZero n) :
    ∃ g : X ⟶ EM k, g ≫ (cocycles (ZMod 2) k).ι = coDifference u x c ∧
      RelCylinder (A ⊔ B) (emZero k) g := by
  obtain ⟨H, hH⟩ := exists_endpointCycle _ (hu.closed_difference (coPath x) (fst _ _ ≫ c))
  refine ⟨ι₁ ≫ H, ?_, H, ?_, rfl, ?_⟩
  · rw [Category.assoc, hH, comp_coDifference, ι₁_coPath, ι₁_fst_assoc]
  · apply (cancel_mono (cocycles (ZMod 2) k).ι).mp
    rw [Category.assoc, hH, comp_coDifference, ι₀_coPath, ι₀_fst_assoc, hu.difference_left hr]
    rfl
  · apply (cancel_mono (cocycles (ZMod 2) k).ι).mp
    rw [Category.assoc, hH, hu.difference_fixed hr x c A B hx hc]
    rfl

end HigherToposTheory.WielandTower
