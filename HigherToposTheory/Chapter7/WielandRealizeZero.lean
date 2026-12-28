module

public import HigherToposTheory.Chapter7.WielandValueAdd

/-!
# Zero operations on shifted cocycle products

The constant map realizes any free element whose cyclic and loop coefficients
vanish. This also handles squares of elements below the shift, even when the
square itself lies above the shift.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- Vanishing of both evaluations suffices for realization by the zero map. -/
theorem realizes_of_zero_values (v : (freeOn d).grade k)
    (h : ∀ a, (opValue d t k v a).val = 0)
    (hl : ∀ a, (loopValue d t k v a).val = 0) :
    Realizes d t k v (emZero (k - t)) where
  point := rfl
  coeff a := (h a).symm
  loops a := by
    have hz : loopValue d t k v a = ⟨0, fun _ => rfl⟩ := Subtype.ext (hl a)
    rw [comp_emZero, hz, cyclicLoopCoordinate_zero]
    exact RelCylinder.refl _ _

/-- The zero map realizes the zero vector in every grade and at every shift. -/
theorem realizes_zero : Realizes d t k 0 (emZero (k - t)) :=
  realizes_of_zero_values d t k 0 (opValue_zero d t k) (loopValue_zero d t k)

end HigherToposTheory.WielandTower
