module

public import HigherToposTheory.Chapter7.WielandSuspendedAdditive

/-!
# Subtracting a primitive lift

In the suspension argument for HTT Warning 7.2.2.31, subtracting a primitive
lift moves a class into the suspension kernel while preserving primitivity.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n k : ℕ} {a b : PointH (zeroVertex (ZMod 2) n) k}

/-- Subtracting a primitive class preserves and reflects primitivity. -/
theorem UnaryPrimitive.sub_iff (hb : UnaryPrimitive b) :
    UnaryPrimitive (a - b) ↔ UnaryPrimitive a := by
  unfold UnaryPrimitive at hb ⊢
  extract_lets at hb ⊢
  rw [map_sub, map_sub, map_sub, hb, sub_add_sub_comm, sub_left_inj]

/-- The difference of two primitive classes is primitive. -/
theorem UnaryPrimitive.sub (ha : UnaryPrimitive a) (hb : UnaryPrimitive b) :
    UnaryPrimitive (a - b) :=
  hb.sub_iff.mpr ha

end HigherToposTheory.WielandTower
