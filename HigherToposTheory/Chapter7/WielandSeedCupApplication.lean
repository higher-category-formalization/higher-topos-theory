module

public import HigherToposTheory.Chapter7.WielandSeedCupCriterion
public import HigherToposTheory.Chapter7.WielandSeedCupMultiply
public import HigherToposTheory.Chapter7.WielandSeedKernelStage

/-!
# Initial comparison from multiplicative splitting

For HTT Warning 7.2.2.31, the section of the first restriction is already
linear and commutes with squares. If the free evaluations generate under
sums, squares and cups, the remaining test is compatibility with products
of pairs of pointed classes, including those in different degrees.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open SeedKernel JointTower StartTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)

/-- Detection by the lift forces each split section to preserve products. -/
theorem multiplicative_of_kernel (hk : E.R.Kernel) (D : Split E) : Multiplicative D :=
  (multiplicative_iff D).mpr (cup_of_kernel D hk)

/-- Under generation, it suffices to find one multiplicative section. -/
theorem kernel_iff_exists_multiplicative (hg : ∀ k a, Hull (Free E) k a) :
    E.R.Kernel ↔ ∃ D : Split E, Multiplicative D := by
  constructor
  · intro hk
    obtain ⟨D⟩ := exists_split E
    exact ⟨D, multiplicative_of_kernel E hk D⟩
  · rintro ⟨D, hd⟩
    exact (kernel_iff_cup D hg).mpr ((multiplicative_iff D).mp hd)

/-- Keep both the stage and the base map of the given seed. -/
theorem exists_initial (hg : ∀ k a, Hull (Free E) k a) (hm : ∃ D : Split E, Multiplicative D) :
    ∃ U : Compared (input z 0) 0 z 0, U.A = E.R.stage ∧ HEq U.base E.R.j := by
  have hk := (kernel_iff_exists_multiplicative E hg).mpr hm
  exact ⟨compared E.R hk, compared_stage E.R hk, heq_of_eq (compared_base E.R hk)⟩

end HigherToposTheory.WielandTower.SeedCup
