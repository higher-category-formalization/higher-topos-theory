module

public import HigherToposTheory.Chapter7.WielandSeedBasisTest
public import HigherToposTheory.Chapter7.WielandVertexMixSupport

/-!
# Mixed products in degree zero

For HTT Warning 7.2.2.31, vanishing of positive-degree pointed cohomology
puts every pair of nonzero homogeneous classes in degree zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup SeedBasis

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- The mixed test on all nonzero classes is equivalent to preservation of
all degree-zero products, including the diagonal and products with zero. -/
theorem mixed_iff {E : Evaluated z} (D : Split E)
    (ho : ∀ k, 0 < k → Subsingleton (PointH z k)) :
    Mixed D (fun k => ({a | a ≠ 0} : Set (PointH z k))) ↔
      ∀ a b : PointH z 0, D.value 0 (product a b) = product (D.value 0 a) (D.value 0 b) := by
  constructor
  · exact fun h => (multiplicative_iff_mixed D _ (span_support z)).mpr h 0 0
  · intro h p q a ha b hb _
    have hp : p = 0 := Nat.eq_zero_of_not_pos fun hp => ha ((ho p hp).elim a 0)
    have hq : q = 0 := Nat.eq_zero_of_not_pos fun hq => hb ((ho q hq).elim b 0)
    subst p q
    exact h a b

end HigherToposTheory.WielandTower.VertexMix
