module

public import HigherToposTheory.Chapter7.WielandSeedCupEvaluation

/-!
# Free coordinates of the first Wieland differential

For the unshifted comparison in HTT Warning 7.2.2.31, the free-class sum
test applies to every coordinate, including those of positive degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel SeedCup StartTower
  JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- Each coordinate of the first differential is an evaluated free class. -/
theorem q_free (E : Evaluated z) (i : Σ k, (syzygy (input z 0) 1).grade k) :
    Free E (F i) (pointRep (gemPoint d) (E.R.q ≫ gemProjection F i)
      (congrArg ((gemProjection F i).app _) E.R.hq.point)) := by
  have transport {j k : ℕ} (e : j = k) (a : PointH (gemPoint d) j) :
      Free E k (cast (congrArg (PointH (gemPoint d)) e) a) → Free E j a := by
    subst k
    exact id
  apply transport (generatorDegree_apply (input z 0) 1 0 i)
  exact ⟨kernelVectors (input z 0) 0 i, (E.coordinates i (Nat.zero_le _)).symm⟩

end HigherToposTheory.WielandTower.SumTest
