module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed
public import HigherToposTheory.Chapter7.WielandJointTowerData

/-!
# The initial compared stage of the Wieland tower

For HTT Warning 7.2.2.31, the strict lift of the seed provides the first
fiber comparison once its projection detects the prescribed kernel.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {t : ℕ}

/-- The initial stage written with the source degrees of the seed. -/
noncomputable abbrev Seed.stage (R : Seed z t) : GeometricStage (input z t) t 0 :=
  ⟨_, gemPoint _, R.q, R.hq.point⟩

/-- The seed map and the initial fiber projection kill the same pointed classes. -/
def Seed.Kernel (R : Seed z t) : Prop :=
  ∀ n, LinearMap.ker (pointPullLinear R.j n) =
    LinearMap.ker (pointPullLinear (projection R.stage) n)

/-- Projecting the strict lift recovers the seed map as a pointed map. -/
theorem Seed.project_lift (R : Seed z t) :
    R.b.comp (projection R.stage) (by simp only [comp_const]) = R.j :=
  RelativeMorphism.ext R.over

/-- Start the compared tower with the given lift, retaining its surjectivity. -/
theorem Seed.exists_compared (R : Seed z t) (hk : R.Kernel) :
    ∃ U : Compared (input z t) t z 0, U.A = R.stage ∧
      (∀ n, Function.Surjective (pointPullLinear U.j n)) := by
  refine ⟨⟨R.stage, R.compatible, R.b, ?_, ?_⟩, rfl, R.liftSurj⟩
  · rw [R.project_lift]
    exact R.surj
  · rw [R.project_lift]
    exact hk

end HigherToposTheory.WielandTower.StartTower
