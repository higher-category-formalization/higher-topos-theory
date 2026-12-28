module

public import HigherToposTheory.Chapter7.WielandSeedBasisLeft
public import HigherToposTheory.Chapter7.WielandSeedBasisLinear
public import HigherToposTheory.Chapter7.WielandSeedBasisRight
public import HigherToposTheory.Chapter7.WielandSeedBasisSpan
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

/-- It suffices to check preservation on pairs drawn from spanning sets in the two degrees. -/
theorem matches_all (D : Split E) (p q : ℕ) (s : Set (PointH z p)) (t : Set (PointH z q))
    (hs : Submodule.span (ZMod 2) s = ⊤) (ht : Submodule.span (ZMod 2) t = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ t, Matches D p q a b) : ∀ a b, Matches D p q a b := by
  intro a b
  refine eq_of_span s (fun x => D.value (p + q) (product x b))
    (fun x => product (D.value p x) (D.value q b)) ?_ ?_ hs ?_ a
  · intro x y
    rw [product_add_left, value_add]
  · intro x y
    rw [value_add, product_add_left]
  · intro x hx
    refine eq_of_span t (fun y => D.value (p + q) (product x y))
      (fun y => product (D.value p x) (D.value q y)) ?_ ?_ ht (h x hx) b
    · intro y y'
      rw [product_add_right, value_add]
    · intro y y'
      rw [value_add, product_add_right]

end HigherToposTheory.WielandTower.SeedBasis
