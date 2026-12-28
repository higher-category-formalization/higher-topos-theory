module

public import HigherToposTheory.Chapter7.WielandUniversalPrimitive
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandFiberAdjustment

/-! # Making a universal primitive vanish on the cocycle fiber -/

public section

open CategoryTheory Simplicial SSet
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- If the restriction of a universal primitive represents zero, extend its
nullhomotopy over the cochain space while keeping the coboundary fixed. -/
theorem UniversalPrimitive.adjust {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (h : UniversalPrimitive f u)
    (g : EM n ⟶ EM k) (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k)
    (he : g ≫ (cocycles (ZMod 2) k).ι = (cocycles (ZMod 2) n).ι ≫ u)
    (hz : pointRep (zeroVertex (ZMod 2) n) g hg = 0) : HasRelativePrimitive f := by
  obtain ⟨H, h₀, h₁, _⟩ := (pointRep_eq_zero_iff _ g hg).mp hz
  obtain ⟨w, hw, hb⟩ := exists_fiber_adjustment (cocycles (ZMod 2) n)
    (coboundaryToCocycles (ZMod 2) k) u (coZero k) (H ≫ (cocycles (ZMod 2) k).ι)
    (by rw [← Category.assoc, h₀, he])
    (by rw [← Category.assoc, h₁]; rfl)
    (by
      rw [← Category.assoc (cocycles (ZMod 2) n).ι u, ← he]
      simp only [Category.assoc, cocycles_ι_coboundary, comp_emZero])
  exact ⟨w, hw, hb.trans h.boundary⟩

end HigherToposTheory.WielandTower
