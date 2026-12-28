module

public import HigherToposTheory.Chapter7.WielandCochainDifference

public import HigherToposTheory.Chapter7.WielandCochainSumBoundary

/-!
# Closed differences of universal primitives

Translating a cochain by a cocycle preserves its coboundary. The two values
of a universal primitive therefore have equal coboundary and cancel after
applying the mod-two coboundary map.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
  {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k}

/-- The difference under cocycle translation is closed, even in degree zero. -/
theorem UniversalPrimitive.closed_difference (hu : UniversalPrimitive f u)
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) :
    coDifference u x c ≫ coboundaryToCocycles (ZMod 2) k = emZero (k + 1) := by
  have h : coSum x (c ≫ (cocycles (ZMod 2) n).ι) ≫ coboundaryToCocycles (ZMod 2) n =
      x ≫ coboundaryToCocycles (ZMod 2) n := by
    rw [coSum_coboundary, Category.assoc, cocycles_ι_coboundary, comp_emZero, emAdd_emZero]
  rw [coDifference, coSum_coboundary, Category.assoc, Category.assoc, hu.boundary,
    ← Category.assoc, h, Category.assoc, emAdd_self]

end HigherToposTheory.WielandTower
