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

end HigherToposTheory.WielandTower.SeedCup
