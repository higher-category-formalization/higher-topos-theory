module

public import HigherToposTheory.Chapter7.WielandSeedBasisPair

/-!
# Testing cup products on homogeneous generators

For HTT Warning 7.2.2.31, index generators by both their degree and their
class so that the test omits exactly the diagonal products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The section preserves products of distinct homogeneous generators. -/
@[expose] def Mixed (D : Split E) (S : ∀ k, Set (PointH z k)) : Prop :=
  ∀ p q, ∀ a ∈ S p, ∀ b ∈ S q,
    (⟨p, a⟩ : Σ k, PointH z k) ≠ ⟨q, b⟩ → Matches D p q a b

end HigherToposTheory.WielandTower.SeedBasis
