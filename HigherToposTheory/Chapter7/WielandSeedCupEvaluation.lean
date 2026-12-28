module

public import HigherToposTheory.Chapter7.WielandSeedKernelKernel

/-!
# Evaluated free classes on the initial product

For HTT Warning 7.2.2.31, describe generation after pullback to the first
fiber in terms of ordinary pointed cohomology classes.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A class on the initial product obtained by evaluating a free class. -/
def Free (E : Evaluated z) (k : ℕ) (a : PointH E.R.stage.x k) : Prop :=
  ∃ u, E.A.map k u (Nat.zero_le k) = a

/-- Generation at shift zero means every pointed class has the same pullback
to the first fiber as some evaluated free class. -/
theorem generated_iff (E : Evaluated z) :
    E.Generated ↔ ∀ k (a : PointH E.R.stage.x k),
      ∃ b, Free E k b ∧ pointPullLinear (projection E.R.stage) k b =
        pointPullLinear (projection E.R.stage) k a := by
  constructor
  · intro h k a
    obtain ⟨u, hu⟩ := h k (fun _ => a)
    exact ⟨_, ⟨u, rfl⟩, congrFun hu (Nat.zero_le k)⟩
  · intro h k a
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h k (a (Nat.zero_le k))
    exact ⟨u, funext fun _ => hu⟩

end HigherToposTheory.WielandTower.SeedCup
