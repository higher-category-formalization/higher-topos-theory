module

public import HigherToposTheory.Chapter7.WielandCycleTestExclude
public import HigherToposTheory.Chapter7.WielandCycleTestLarge
import HigherToposTheory.Chapter7.WielandCycleTestMinor
import HigherToposTheory.Chapter7.WielandCycleTestSupport

/-!
# The graded obstruction on degreewise finite inputs

When there are finitely many simplices in the degree under test, every
functional is represented by a finite cycle. Testing both orders of the
external product therefore constrains the full pointed group.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌} (E : Evaluated x)

/-- The rank bound only needs finiteness in the degree being tested. -/
theorem rank_bound (hg : E.Generated) (n : ℕ) [Finite (X _⦋n + 1⦌)] :
    Module.rank (ZMod 2) (PointH x (n + 1)) ≤ 1 :=
  rank_of_minors (minor E (E.kernel_iff.mpr hg) (n := n))

/-- For degreewise finite inputs, at most one positive degree contributes,
and the group in that degree has rank at most one. -/
theorem necessary (hg : E.Generated) (h : ∀ n : ℕ, Finite (X _⦋n + 1⦌)) :
    (∃ k : ℕ, ∀ n : ℕ, n ≠ k → Subsingleton (PointH x (n + 1))) ∧
      ∀ n : ℕ, Module.rank (ZMod 2) (PointH x (n + 1)) ≤ 1 := by
  obtain ⟨k, hk⟩ := support E (E.kernel_iff.mpr hg)
  refine ⟨⟨k, fun n => hk n (h n)⟩, fun n => ?_⟩
  let := h n
  exact rank_bound E hg n

end HigherToposTheory.WielandTower.CycleTest
