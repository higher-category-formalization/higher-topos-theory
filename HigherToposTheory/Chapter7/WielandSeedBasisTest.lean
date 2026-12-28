module

public import HigherToposTheory.Chapter7.WielandSeedBasisPair
public import HigherToposTheory.Chapter7.WielandSeedBasisDiagonal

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

/-- On a degreewise spanning family, the top square supplies the diagonal products. -/
theorem multiplicative_iff_mixed (D : Split E) (S : ∀ k, Set (PointH z k))
    (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤) :
    Multiplicative D ↔ Mixed D S := by
  constructor
  · intro h p q a _ b _ _
    exact h p q a b
  · intro h p q
    apply matches_all D p q (S p) (S q) (hs p) (hs q)
    intro a ha b hb
    by_cases e : (⟨p, a⟩ : Σ k, PointH z k) = ⟨q, b⟩
    · cases e
      exact value_diagonal D p a
    · exact h p q a ha b hb e

end HigherToposTheory.WielandTower.SeedBasis
