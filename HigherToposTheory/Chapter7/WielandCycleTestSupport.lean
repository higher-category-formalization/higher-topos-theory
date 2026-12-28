module

public import HigherToposTheory.Chapter7.WielandCycleTestMixed
import HigherToposTheory.Chapter7.WielandCycleDetectSeparate

/-!
# Support of positive-degree pointed cohomology

For the unshifted comparison in HTT Warning 7.2.2.31, the mixed product
test detects nonzero classes in distinct degrees using arbitrary cycles.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Among positive degrees with finitely many simplices, the kernel condition
allows nonzero pointed cohomology in at most one degree. -/
theorem support (E : Evaluated x) (hk : E.R.Kernel) :
    ∃ k : ℕ, ∀ n : ℕ, Finite (X _⦋n+1⦌) → n ≠ k → Subsingleton (PointH x (n+1)) := by
  by_cases h : ∃ k : ℕ, Finite (X _⦋k+1⦌) ∧ Nontrivial (PointH x (k+1))
  · obtain ⟨k, hkfin, hknz⟩ := h
    obtain ⟨b, hb⟩ := exists_ne (0 : PointH x (k+1))
    obtain ⟨M, hM⟩ := CycleDetect.separate b hb
    refine ⟨k, fun n hn hne => ?_⟩
    by_contra! hnt
    obtain ⟨a, ha⟩ := exists_ne (0 : PointH x (n+1))
    obtain ⟨L, hL⟩ := CycleDetect.separate a ha
    have hz := mixed E hk hne a b L M
    simp [hL, hM] at hz
  · exact ⟨0, fun n hn _ => not_nontrivial_iff_subsingleton.mp fun hnt => h ⟨n, hn, hnt⟩⟩

end HigherToposTheory.WielandTower.CycleTest
