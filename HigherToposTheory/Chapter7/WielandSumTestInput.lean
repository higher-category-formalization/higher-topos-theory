module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
import HigherToposTheory.Chapter7.WielandComparisonComposite
import HigherToposTheory.Chapter7.WielandCylinderRestriction
import HigherToposTheory.Chapter7.WielandStartTowerCoordinates

/-!
# Pointed inputs to the Wieland sum test

For HTT Warning 7.2.2.31, precomposing the unshifted comparison with a pointed
test map preserves its nullhomotopy and pulls back every indexing class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel GEMBasis StartTower JointTower

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- Each input to the sum test is killed by the first differential. -/
theorem input_null (E : Evaluated z) (f : PMap x z) :
    RelCylinder (.ofSimplex x) ((f.comp E.R.j (by simp) : PMap x (gemPoint d)).map ≫ E.R.q)
      (SSet.const (gemPoint F)) := by
  simpa using E.R.null.precomp_pointed (.ofSimplex x) f.map (by rw [f.comm]; simp)

/-- The coordinate indexed by a class reads its pullback along the test map. -/
theorem input_value (E : Evaluated z) (f : PMap x z) (k : ℕ) (a : PointH z k) :
    pointPullLinear (f.comp E.R.j (by simp)) k (cls d ⟨k, fun _ => a⟩) =
      pointPullLinear f k a := by
  rw [pointPullLinear_comp, LinearMap.comp_apply]
  exact congrArg (pointPullLinear f k) (E.R.coordinate ⟨k, fun _ => a⟩ (Nat.zero_le _))

end HigherToposTheory.WielandTower.SumTest
