module

public import HigherToposTheory.Chapter7.WielandSeedKernelData
import HigherToposTheory.Chapter7.WielandProductNull
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Testing nullity after the first Wieland differential

For the sum construction in HTT Warning 7.2.2.31, pulling back a projected
representative amounts definitionally to precomposing its simplicial map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel StartTower JointTower

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- A pointed test map has null composite exactly when it kills each coordinate class. -/
theorem null_iff (E : Evaluated z) (p : PMap x (gemPoint d)) :
    RelCylinder (.ofSimplex x) (p.map ≫ E.R.q) (SSet.const (gemPoint F)) ↔
      ∀ i, pointPullLinear p (F i) (pointRep (gemPoint d) (E.R.q ≫ gemProjection F i)
        (congrArg ((gemProjection F i).app _) E.R.hq.point)) = 0 :=
  relCylinder_gem_zero_iff_pointRep x F (p.map ≫ E.R.q)
    ((congrArg (E.R.q.app _) (pointedMapEquiv _ _ p).property).trans E.R.hq.point)

end HigherToposTheory.WielandTower.SumTest
