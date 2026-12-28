module

public import HigherToposTheory.Chapter7.WielandSeedCupApplication
import HigherToposTheory.Chapter7.WielandSeedBasisLeft
import HigherToposTheory.Chapter7.WielandSeedBasisRight

/-!
# Cross terms in the unshifted Wieland comparison

For HTT Warning 7.2.2.31, pull a product back along a lift of the sum
of two pointed maps. The two diagonal terms cancel by naturality.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SeedKernel SeedCup SeedBasis

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌}

/-- Under the kernel condition, a lift reading the sum forces the mixed products to agree. -/
theorem cross {E : Evaluated z} (D : Split E) (hk : E.R.Kernel) (f g : PMap x z)
    (t : PMap x (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point))
    (ht : ∀ k (a : PointH z k), pointPullLinear t k (D.value k a) =
      pointPullLinear f k a + pointPullLinear g k a)
    {p q : ℕ} (a : PointH z p) (b : PointH z q) :
    product (pointPullLinear f p a) (pointPullLinear g q b) =
      product (pointPullLinear g p a) (pointPullLinear f q b) := by
  have h := ht (p + q) (product a b)
  rw [multiplicative_of_kernel E hk D p q, pull_product, ht, ht, pull_product, pull_product,
    product_add_left, product_add_right, product_add_right, ← add_assoc,
    add_right_cancel_iff, add_assoc, add_eq_left] at h
  exact add_right_cancel (h.trans (ZModModule.add_self _).symm)

end HigherToposTheory.WielandTower.SumTest
