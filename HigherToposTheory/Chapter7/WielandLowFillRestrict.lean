module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedBasisTest

/-!
# Restricting the Wieland product tests to degrees at least two

For HTT Warning 7.2.2.31, vanishing in degrees zero and one excludes
those degrees from any family of nonzero pointed cohomology classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis

variable {X : SSet.{0}} {x : X _⦋0⦌}

private theorem degree_of_mem (S : ∀ k, Set (PointH x k))
    (hz : ∀ k, (0 : PointH x k) ∉ S k) (hl : ∀ k, k < 2 → Subsingleton (PointH x k))
    {k : ℕ} {a : PointH x k} (ha : a ∈ S k) : 2 ≤ k := by
  by_contra! h
  exact hz k ((hl k h).elim a 0 ▸ ha)

/-- Every retained coordinate has degree at least two. -/
theorem bound (S : ∀ k, Set (PointH x k)) (hz : ∀ k, (0 : PointH x k) ∉ S k)
    (hl : ∀ k, k < 2 → Subsingleton (PointH x k)) (i : Subtype (keep S)) : 2 ≤ deg S i :=
  degree_of_mem S hz hl i.property

/-- It suffices to test distinct selected classes when both degrees are at least two. -/
theorem mixed_high {E : Evaluated x} (D : Split E) (S : ∀ k, Set (PointH x k))
    (hz : ∀ k, (0 : PointH x k) ∉ S k) (hl : ∀ k, k < 2 → Subsingleton (PointH x k))
    (hm : ∀ p q, 2 ≤ p → 2 ≤ q → ∀ a ∈ S p, ∀ b ∈ S q,
      (⟨p, a⟩ : Σ k, PointH x k) ≠ ⟨q, b⟩ → Matches D p q a b) : Mixed D S := by
  intro p q a ha b hb
  exact hm p q (degree_of_mem S hz hl ha) (degree_of_mem S hz hl hb) a ha b hb

end HigherToposTheory.WielandTower.LowFill
