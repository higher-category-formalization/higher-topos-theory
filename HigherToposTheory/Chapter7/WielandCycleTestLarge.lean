module

public import HigherToposTheory.Chapter7.WielandSeedKernelKernel
public import HigherToposTheory.Chapter7.WielandCycleTestRank
import HigherToposTheory.Chapter7.WielandCycleTestMinor

/-!
# A rank obstruction to unshifted generation

For the unshifted comparison in the study of HTT Warning 7.2.2.31,
evaluation on finite cycles tests the full pointed cohomology group.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Rank greater than one in any positive degree with finitely many simplices
rules out generation by the evaluated seed. -/
theorem large (E : Evaluated x) {n : ℕ} [Finite (X _⦋n + 1⦌)]
    (h : 1 < Module.rank (ZMod 2) (PointH x (n + 1))) : ¬ E.Generated :=
  fun hg => h.not_ge (rank_of_minors (minor E (E.kernel_iff.mpr hg) (n := n)))

end HigherToposTheory.WielandTower.CycleTest
