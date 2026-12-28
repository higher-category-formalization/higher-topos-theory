module

public import HigherToposTheory.Chapter7.WielandSumTestFree
import HigherToposTheory.Chapter7.WielandSumTestCoordinates
import HigherToposTheory.Chapter7.WielandSumTestNull
import HigherToposTheory.Chapter7.WielandComparisonStrict

/-!
# Lifting sums to the first Wieland fiber

For HTT Warning 7.2.2.31, every coordinate of the first attachment represents
a free class. Its pullback therefore vanishes on a coordinatewise sum whenever
it vanishes on both summands.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel GEMBasis StartTower JointTower

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- A coordinatewise sum of two maps null after the attachment lifts strictly
through the first fiber projection. -/
theorem lift_sum (E : Evaluated z) (p q r : PMap x (gemPoint d))
    (h : ∀ i, pointPullLinear r (d i) (cls d i) =
      pointPullLinear p (d i) (cls d i) + pointPullLinear q (d i) (cls d i))
    (hp : RelCylinder (.ofSimplex x) (p.map ≫ E.R.q) (SSet.const (gemPoint F)))
    (hq : RelCylinder (.ofSimplex x) (q.map ≫ E.R.q) (SSet.const (gemPoint F))) :
    ∃ t : PMap x (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point),
      t.map ≫ (projection E.R.stage).map = r.map := by
  have hr : RelCylinder (.ofSimplex x) (r.map ≫ E.R.q) (SSet.const (gemPoint F)) := by
    apply (null_iff E r).mpr
    intro i
    rw [free_sum E p q r h _ _ (q_free E i), (null_iff E p).mp hp i,
      (null_iff E q).mp hq i, add_zero]
  obtain ⟨t, ht, _⟩ := NextComparison.lift_target E.R.q (gemPoint d) (gemPoint F)
    E.R.hq.point x r hr
  exact ⟨t, ht⟩

end HigherToposTheory.WielandTower.SumTest
