module

public import HigherToposTheory.Chapter7.WielandStartTowerCompared
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# The chosen initial comparison for the Wieland tower

For HTT Warning 7.2.2.31, retain the strict lift of the unshifted seed
so that the comparison tower starts with this particular pointed map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open WielandUnstableSquares WielandUnstableSquares.TensorResolution StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- The witness of `Seed.exists_compared` with the seed's stage and lift exposed. -/
@[expose] noncomputable def compared (R : Seed z 0) (hk : R.Kernel) :
    Compared (input z 0) 0 z 0 where
  A := R.stage
  compatible := R.compatible
  j := R.b
  surj := by rw [R.project_lift]; exact R.surj
  ker := by rw [R.project_lift]; exact hk

variable (R : Seed z 0) (hk : R.Kernel)

/-- The comparison starts at the realization of the chosen matrix. -/
theorem compared_stage : (compared R hk).A = R.stage :=
  show (compared R hk).A = initialStage (input z 0) 0 R.q R.hq from rfl

/-- The base map of the initial comparison is the original seed map. -/
theorem compared_base : (compared R hk).base = R.j :=
  R.project_lift

end HigherToposTheory.WielandTower.SeedKernel
