module

public import HigherToposTheory.Chapter7.WielandGEMBasisFree
import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# Reading section values along lifts to the first Wieland fiber

For HTT Warning 7.2.2.31, a lift of a pointed test map reads each section
value by pulling back the corresponding coordinate of the initial product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup GEMBasis

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌} {E : Evaluated z}

local notation "d" => coverDegrees (input z 0) 0
local notation "w" => (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point)

/-- Pullback of a section value depends only on the projection of the lift. -/
theorem lift_value (D : Split E) (t : PMap x w) (r : PMap x (gemPoint d))
    (ht : t.map ≫ (projection E.R.stage).map = r.map) (k : ℕ) (a : PointH z k) :
    pointPullLinear t k (D.value k a) = pointPullLinear r k (cls d ⟨k, fun _ => a⟩) := by
  have h : (t.comp (projection E.R.stage) (by simp) : PMap x (gemPoint d)) = r :=
    RelativeMorphism.ext ht
  rw [← h, pointPullLinear_comp, LinearMap.comp_apply]
  exact congrArg (pointPullLinear t k) (projection_value D ⟨k, fun _ => a⟩).symm

end HigherToposTheory.WielandTower.SumTest
