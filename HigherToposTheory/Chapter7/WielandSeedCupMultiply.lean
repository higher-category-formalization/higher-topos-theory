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

/-- The section preserves cup products exactly when its image is closed under them. -/
theorem multiplicative_iff (D : Split E) : Multiplicative D ↔ CupClosed D.Image := by
  rw [product_closed_iff]
  constructor
  · intro h p q a b ha hb
    rw [D.image_value_iff, pull_product, h p q,
      (D.image_value_iff p a).mp ha, (D.image_value_iff q b).mp hb]
  · intro h p q a b
    have him (k : ℕ) (x : PointH z k) : D.Image k (D.value k x) := by
      rw [D.image_value_iff, D.left_value]
    have hprod := h p q _ _ (him p a) (him q b)
    simpa only [D.image_value_iff, pull_product, D.left_value] using hprod

end HigherToposTheory.WielandTower.SeedCup
