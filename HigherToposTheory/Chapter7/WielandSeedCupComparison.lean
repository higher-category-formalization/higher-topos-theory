module

public import HigherToposTheory.Chapter7.WielandSeedCupSection
public import HigherToposTheory.Chapter7.WielandSeedCupEvaluation

/-!
# The section image at the first Wieland comparison

For HTT Warning 7.2.2.31, compare the image of the chosen section with
pullback from the initial product along the first fiber projection.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The section image consists of the pullbacks of evaluated free classes. -/
theorem image_iff (D : Split E) (k : ℕ)
    (a : PointH (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) k) :
    D.Image k a ↔ ∃ b, Free E k b ∧ pointPullLinear (projection E.R.stage) k b = a := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := coverMap_onto (input z 0) k u
    exact ⟨_, ⟨v, rfl⟩, (congrFun (D.eval k v) (Nat.zero_le k)).symm⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, congrFun (D.eval k v) (Nat.zero_le k)⟩

/-- The initial kernel condition holds exactly when the section image
exhausts the range of pullback along the first projection in every degree. -/
theorem kernel_iff_image (D : Split E) :
    E.R.Kernel ↔ ∀ k a, D.Image k a ↔
      a ∈ LinearMap.range (pointPullLinear (projection E.R.stage) k) := by
  rw [E.kernel_iff, generated_iff]
  constructor
  · intro h k a
    rw [image_iff]
    constructor
    · rintro ⟨b, _, hb⟩
      exact ⟨b, hb⟩
    · rintro ⟨b, rfl⟩
      exact h k b
  · intro h k a
    exact (image_iff D k _).mp ((h k _).mpr ⟨a, rfl⟩)

end HigherToposTheory.WielandTower.SeedCup
