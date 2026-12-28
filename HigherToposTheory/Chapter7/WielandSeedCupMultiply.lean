module

public import HigherToposTheory.Chapter7.WielandSeedCupNatural
public import HigherToposTheory.Chapter7.WielandSeedCupValues

/-!
# Cup products and the initial section

For HTT Warning 7.2.2.31, restriction along the strict lift recovers each
input of the section. Thus a product in the image has a prescribed preimage,
even when the two factors have different degrees.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The section preserves pointed cup products in all pairs of degrees. -/
@[expose] def Multiplicative (D : Split E) : Prop :=
  ∀ p q (a : PointH z p) (b : PointH z q),
    D.value (p + q) (product a b) = product (D.value p a) (D.value q b)

end HigherToposTheory.WielandTower.SeedCup
