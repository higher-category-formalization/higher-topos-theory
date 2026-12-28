module

public import HigherToposTheory.Chapter7.WielandSeedCupMultiply

/-!
# Preservation of pointed cup products on spanning sets

For HTT Warning 7.2.2.31, consider the multiplicativity of a split section
one pair of homogeneous classes at a time.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The section preserves the pointed cup product of this pair of classes. -/
@[expose] def Matches (D : Split E) (p q : ℕ) (a : PointH z p) (b : PointH z q) : Prop :=
  D.value (p + q) (product a b) = product (D.value p a) (D.value q b)

end HigherToposTheory.WielandTower.SeedBasis
