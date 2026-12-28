module

public import HigherToposTheory.Chapter7.WielandFreeTestRank
public import HigherToposTheory.Chapter7.WielandFreeTestSupport
public import HigherToposTheory.Chapter7.WielandFreeTestEvaluation
import HigherToposTheory.Chapter7.WielandFreeCycleApplication

/-!
# The graded obstruction for an arbitrary unshifted input

Finite cycles separate pointed classes even when the set of simplices
in the degree under test is infinite. This makes the rank and support
constraints on cycle evaluations constraints on cohomology itself.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Evaluation on all finite cycles embeds the positive-degree pointed group. -/
theorem injective (x : X _⦋0⦌) (n : ℕ) : Function.Injective (ev x n) := by
  have hz (a : PointH x (n + 1)) (ha : ev x n a = 0) : a = 0 := by
    obtain ⟨p, rfl⟩ := a.eq_homotopyClass
    have hp := (pointedMapEquiv x _ p).property
    by_contra h
    obtain ⟨s, hs, he⟩ := FreeCycle.detect p.map hp h
    have hzero := congrFun ha (⟨s, hs⟩ : Cycles X n)
    exact one_ne_zero (he.symm.trans ((ev_rep p.map hp ⟨s, hs⟩).symm.trans hzero))
  intro a b hab
  exact sub_eq_zero.mp (hz (a - b) (by rw [map_sub, hab, sub_self]))

/-- Generation for the unshifted comparison permits at most one positive
cohomology degree, of rank at most one, without any finiteness assumptions. -/
theorem necessary (E : Evaluated x) (hg : E.Generated) :
    (∃ k : ℕ, ∀ n : ℕ, n ≠ k → Subsingleton (PointH x (n + 1))) ∧
      ∀ n : ℕ, Module.rank (ZMod 2) (PointH x (n + 1)) ≤ 1 := by
  have hk := E.kernel_iff.mpr hg
  obtain ⟨k, hs⟩ := support E hk
  refine ⟨⟨k, fun n hn => ⟨fun a b => injective x n ?_⟩⟩,
    fun n => rank_bound E hk n (injective x n)⟩
  rw [hs n hn]
  rfl

end HigherToposTheory.WielandTower.FreeTest
