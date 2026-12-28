module

public import HigherToposTheory.Chapter7.WielandFreeTestEvaluation
public import HigherToposTheory.Chapter7.WielandFreeTestMixed
import HigherToposTheory.Chapter7.WielandPointedMaps

/-! # Support of finite-cycle evaluations in positive degrees -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Under the kernel condition, finite cycles detect nonzero pointed classes
in at most one positive degree, even when the simplex sets are infinite. -/
theorem support (E : Evaluated x) (hk : E.R.Kernel) :
    ∃ k : ℕ, ∀ n : ℕ, n ≠ k → ev x n = 0 := by
  by_cases h : ∃ (k : ℕ) (a : PointH x (k + 1)) (s : Cycles X k), ev x k a s ≠ 0
  · obtain ⟨k, a, s, ha⟩ := h
    refine ⟨k, fun n hne => ?_⟩
    ext b t
    suffices ev x n b t * ev x k a s = 0 from (mul_eq_zero.mp this).resolve_right ha
    obtain ⟨p, rfl⟩ := b.eq_homotopyClass
    obtain ⟨q, rfl⟩ := a.eq_homotopyClass
    have hp := (pointedMapEquiv x _ p).property
    have hq := (pointedMapEquiv x _ q).property
    simpa only [← ev_rep p.map hp, ← ev_rep q.map hq] using!
      mixed E hk hne t s p.map q.map hp hq
  · refine ⟨0, fun n _ => ?_⟩
    ext a s
    exact of_not_not fun ha => h ⟨n, a, s, ha⟩

end HigherToposTheory.WielandTower.FreeTest
