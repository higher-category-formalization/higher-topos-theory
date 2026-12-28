module

public import HigherToposTheory.Chapter7.WielandSeedKernelKernel
import HigherToposTheory.Chapter7.WielandCycleTestSupport

/-!
# An obstruction to generation in two distinct positive degrees

For the unshifted comparison in HTT Warning 7.2.2.31, finiteness is needed
only in the two degrees where pointed cohomology is nontrivial.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Nontrivial pointed cohomology in two distinct positive degrees with
finitely many simplices rules out generation by the evaluated seed. -/
theorem exclude (E : Evaluated x) {n m : ℕ} [Finite (X _⦋n + 1⦌)] [Finite (X _⦋m + 1⦌)]
    (hne : n ≠ m) [Nontrivial (PointH x (n + 1))] [Nontrivial (PointH x (m + 1))] :
    ¬ E.Generated := by
  intro hg
  obtain ⟨k, h⟩ := support E (E.kernel_iff.mpr hg)
  by_cases hn : n = k
  · exact not_subsingleton _ (h m inferInstance (hn ▸ hne.symm))
  · exact not_subsingleton _ (h n inferInstance hn)

end HigherToposTheory.WielandTower.CycleTest
