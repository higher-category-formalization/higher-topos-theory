module

public import HigherToposTheory.Chapter7.WielandMixedNextData
import HigherToposTheory.Chapter7.WielandMixedNextFlip
import HigherToposTheory.Chapter7.WielandMixedNextLeft
import HigherToposTheory.Chapter7.WielandMixedNextRight
import HigherToposTheory.Chapter7.WielandMixedNextSum

/-!
# The coboundary of the mixed primitive

For HTT Warning 7.2.2.31, the two initial faces complete the sum obtained
from the cocycle identity on adjacent degeneracies.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

/-- Summing the primitive over all faces recovers the mixed cocycle. -/
theorem formula {X Y : SSet.{0}} {k : ℕ} (F : MixedNext X Y k)
    (x : X _⦋k+3⦌) (y : Y _⦋k+3⦌) :
    (∑ i : Fin (k+4), F.primitive (X.δ i x) (Y.δ i y)) = F.val x y := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← F.face_split x y,
    F.right_split, F.flip_primitive, F.flip_primitive, F.left_split]
  -- The cross term at (δ₁ x, δ₀ y) occurs in both splits.
  have cancel (a b c d : ZMod 2) : a + (b + (d + (a + c) + (c + b))) = d := by
    calc
      _ = d + (a + a) + (b + b) + (c + c) := by ac_rfl
      _ = d := by simp only [CharTwo.add_self_eq_zero, add_zero]
  exact cancel _ _ _ _

end HigherToposTheory.WielandTower.MixedNext
