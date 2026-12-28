module

public import HigherToposTheory.Chapter7.WielandSeedCupValues

/-!
# Additivity and squares for the initial section

For HTT Warning 7.2.2.31, closure of the section image determines how
the section acts on sums and squares, since restriction recovers each input.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

private theorem image_value (D : Split E) (k : ℕ) (a : PointH z k) :
    D.Image k (D.value k a) := by
  rw [D.image_value_iff, D.left_value]

/-- The section preserves addition in each degree. -/
theorem value_add (D : Split E) (k : ℕ) (a b : PointH z k) :
    D.value k (a + b) = D.value k a + D.value k b := by
  simpa only [D.image_value_iff, map_add, D.left_value] using
    (image_value D k a).add (image_value D k b)

/-- The section preserves zero in each degree. -/
theorem value_zero (D : Split E) (k : ℕ) : D.value k 0 = 0 := by
  simpa only [D.image_value_iff, map_zero] using Split.Image.zero D k

/-- The section commutes with pointed Steenrod squares. -/
theorem value_square (D : Split E) (i k : ℕ) (a : PointH z k) :
    D.value (k + i) (pointSqLinear z i k a) = pointSqLinear _ i k (D.value k a) := by
  have h := (image_value D k a).square i
  have e : pointPullLinear E.R.b (k + i) (pointSqLinear _ i k (D.value k a)) =
      pointSqLinear z i k (pointPullLinear E.R.b k (D.value k a)) :=
    (pointedPullHom E.R.b).comm_sq i k (D.value k a)
  rwa [D.image_value_iff, e, D.left_value] at h

end HigherToposTheory.WielandTower.SeedBasis
