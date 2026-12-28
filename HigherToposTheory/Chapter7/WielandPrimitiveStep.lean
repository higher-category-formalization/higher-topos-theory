module

public import HigherToposTheory.Chapter7.WielandPrimitiveLift
public import HigherToposTheory.Chapter7.WielandPrimitiveSub

/-!
# Reduction of primitive classes to the suspension kernel

For HTT Warning 7.2.2.31, subtracting a lift built from square words
preserves primitivity and kills the suspension.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "V" => (fun n => PointH (zeroVertex (ZMod 2) n))

variable {n k : ℕ}

/-- Lift a square expression for the suspension of a primitive class and
apply the kernel hypothesis to the difference. -/
theorem primitive_step {a : V (n+1) (k+1)} (ha : UnaryPrimitive a)
    (hl : UnarySquareSpan n k (unarySuspension n k a))
    (hk : ∀ u, UnaryPrimitive u → unarySuspension n k u = 0 →
      UnarySquareSpan (n+1) (k+1) u) :
    UnarySquareSpan (n+1) (k+1) a := by
  obtain ⟨b, hb, he⟩ := hl.lift
  have hz : unarySuspension n k (a - b) = 0 := by
    rw [map_sub, (unarySuspension_eq_iff _ _).mpr he, sub_self]
  simpa only [sub_add_cancel] using (hk _ (ha.sub hb.primitive) hz).add hb

/-- If suspensions of primitive classes lie in the square span, it suffices
and is necessary to check the square span on primitive classes in the kernel. -/
theorem primitive_kernel_iff
    (hl : ∀ a, UnaryPrimitive a → UnarySquareSpan n k (unarySuspension n k a)) :
    (∀ u, UnaryPrimitive u → unarySuspension n k u = 0 →
      UnarySquareSpan (n+1) (k+1) u) ↔
      ∀ a : V (n+1) (k+1), UnaryPrimitive a → UnarySquareSpan (n+1) (k+1) a :=
  ⟨fun hk a ha => primitive_step ha (hl a ha) hk, fun h u hu _ => h u hu⟩

end HigherToposTheory.WielandTower
