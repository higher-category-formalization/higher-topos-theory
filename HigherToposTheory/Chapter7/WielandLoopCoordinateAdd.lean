module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate

/-!
# Addition of cyclic loop coordinates

The chosen representatives add strictly, so the sum of two relative cylinders
already ends at the representative of the sum.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Addition of loop representatives agrees with addition of their coefficients,
including in degrees zero and one where the coefficients must vanish. -/
theorem cyclicLoopCoordinate_add (m : ℕ) (a b c : {x : ZMod 2 // m - 1 = 0 → x = 0})
    (hc : c.val = a.val + b.val) :
    emAdd (cyclicLoopCoordinate m a) (cyclicLoopCoordinate m b) = cyclicLoopCoordinate m c := by
  have cases₂ : ∀ x y : ZMod 2, x = 0 ∨ y = 0 ∨ x = y := by decide
  rcases cases₂ a.val b.val with ha | hb | hab
  · have h : c = b := Subtype.ext (by rw [hc, ha, zero_add])
    rw [h, show a = ⟨0, fun _ => rfl⟩ from Subtype.ext ha, cyclicLoopCoordinate_zero,
      emZero_emAdd]
  · have h : c = a := Subtype.ext (by rw [hc, hb, add_zero])
    rw [h, show b = ⟨0, fun _ => rfl⟩ from Subtype.ext hb, cyclicLoopCoordinate_zero,
      emAdd_emZero]
  · have h : c = ⟨0, fun _ => rfl⟩ :=
      Subtype.ext (hc.trans (by rw [hab]; exact SimplicialSteenrod.zmod2_add_self _))
    rw [h, Subtype.ext hab, emAdd_self, cyclicLoopCoordinate_zero]

end HigherToposTheory.WielandTower
