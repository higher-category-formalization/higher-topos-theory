module

public import HigherToposTheory.Chapter7.WielandSeedBasisTest
public import HigherToposTheory.Chapter7.WielandSeedCupApplication

/-!
# The initial kernel with at most one nonzero homogeneous class

For HTT Warning 7.2.2.31, if all nonzero pointed classes coincide as
homogeneous classes, there are no mixed products to test. Generation
of the initial product then suffices for the kernel condition.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open JointTower SeedKernel StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

private theorem span_nonzero (z : Z _⦋0⦌) (k : ℕ) :
    Submodule.span (ZMod 2) ({a | a ≠ 0} : Set (PointH z k)) = ⊤ := by
  rw [show ({a | a ≠ 0} : Set (PointH z k)) = Set.univ \ {0} by ext; simp,
    Submodule.span_sdiff_singleton_zero, Submodule.span_univ]

/-- Every split section preserves products if the nonzero homogeneous classes
are supported on a single index, which may itself represent zero. -/
theorem multiplicative_of_single (D : Split E) (i : Σ k, PointH z k)
    (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i) : Multiplicative D := by
  apply (multiplicative_iff_mixed D (fun _ => {a | a ≠ 0}) (span_nonzero z)).mpr
  intro p q a ha b hb hne
  exact (hne ((hu ⟨p, a⟩ ha).trans (hu ⟨q, b⟩ hb).symm)).elim

/-- Under hull generation, a single possible nonzero homogeneous class
suffices for the initial comparison kernel. -/
theorem kernel_of_single (E : Evaluated z) (hg : ∀ k a, Hull (Free E) k a)
    (i : Σ k, PointH z k) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i) :
    E.R.Kernel := by
  obtain ⟨D⟩ := exists_split E
  exact (SeedCup.kernel_iff_exists_multiplicative E hg).mpr
    ⟨D, multiplicative_of_single D i hu⟩

end HigherToposTheory.WielandTower.SeedBasis
