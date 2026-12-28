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

end HigherToposTheory.WielandTower.SeedCup
