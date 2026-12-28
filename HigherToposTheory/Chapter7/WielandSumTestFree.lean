module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedCupEvaluation
import HigherToposTheory.Chapter7.WielandFreeInduction

/-!
# Sums on evaluated free classes

For HTT Warning 7.2.2.31, the coordinate sum of two pointed maps must
also give their sum on the classes of the first differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel SeedCup GEMBasis JointTower StartTower

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0

/-- Additivity on the coordinates extends to all evaluated free classes. -/
theorem free_sum (E : Evaluated z) (p q r : PMap x (gemPoint d))
    (h : ∀ i, pointPullLinear r (d i) (cls d i) =
      pointPullLinear p (d i) (cls d i) + pointPullLinear q (d i) (cls d i))
    (k : ℕ) (a : PointH (gemPoint d) k) (ha : Free E k a) :
    pointPullLinear r k a = pointPullLinear p k a + pointPullLinear q k a := by
  obtain ⟨v, rfl⟩ := ha
  let P (k : ℕ) (b : PointH (gemPoint d) k) :=
    pointPullLinear r k b = pointPullLinear p k b + pointPullLinear q k b
  have add (k : ℕ) (b c : PointH (gemPoint d) k) (hb : P k b) (hc : P k c) :
      P k (b + c) := by
    unfold P at hb hc ⊢
    rw [map_add, map_add, map_add, hb, hc, add_add_add_comm]
  refine freeOn_induction d (fun k u => P k (E.A.map k u (Nat.zero_le k))) ?_ ?_ ?_ ?_ k v
  · intro k
    rw [map_zero]
    change P k 0
    simp [P]
  · intro k u w hu hw
    rw [map_add]
    exact add k _ _ hu hw
  · intro i k u hu
    rw [E.A.comm_sq, shiftedAction_sq _ _ _ _ _ (Nat.zero_le k) (Nat.zero_le _)]
    let b := E.A.map k u (Nat.zero_le k)
    change P (k + i) (pointSqLinear (gemPoint d) i k b)
    have natural (f : PMap x (gemPoint d)) :
        pointPullLinear f (k + i) (pointSqLinear (gemPoint d) i k b) =
          pointSqLinear x i k (pointPullLinear f k b) :=
      (pointedPullHom f).comm_sq i k b
    unfold P at hu ⊢
    rw [natural, natural, natural, hu, map_add]
  · intro i
    rw [← E.reads i (Nat.zero_le _)]
    exact h i

end HigherToposTheory.WielandTower.SumTest
