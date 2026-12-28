module

public import HigherToposTheory.Chapter7.WielandGridTestLinear
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Support of spherical restrictions in positive degrees

For the unshifted comparison in the study of HTT Warning 7.2.2.31, a single
spherical evaluation equal to one detects the only possible degree of
nonzero restriction.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- If products of spherical evaluations in distinct degrees vanish on pointed
representatives, at most one positive degree has nonzero restriction. -/
theorem support
    (h : ∀ n m : ℕ, n ≠ m → ∀ (s : Sp x n) (t : Sp x m)
      (p : X ⟶ EM (n + 1)) (q : X ⟶ EM (m + 1)),
      p.app _ x = zeroVertex (ZMod 2) (n + 1) →
      q.app _ x = zeroVertex (ZMod 2) (m + 1) →
      emEval p s.val * emEval q t.val = 0) :
    ∃ k : ℕ, ∀ n : ℕ, n ≠ k → res x n = 0 := by
  by_cases hn : ∃ (k : ℕ) (a : PointH x (k + 1)) (s : Sp x k), res x k a s = 1
  · obtain ⟨k, a, s, ha⟩ := hn
    refine ⟨k, fun n hnk => ?_⟩
    ext b t
    have eval {i : ℕ} (c : PointH x (i + 1)) (u : Sp x i) :
        res x i c u = emEval c.out.map u.val :=
      (congrArg (fun d => res x i d u) c.out_eq.symm).trans
        (res_rep c.out.map (pointedMapEquiv x _ c.out).property u)
    have hz : res x n b t * res x k a s = 0 := by
      rw [eval, eval]
      exact h n k hnk t s b.out.map a.out.map
        (pointedMapEquiv x _ b.out).property (pointedMapEquiv x _ a.out).property
    rwa [ha, mul_one] at hz
  · refine ⟨0, fun n _ => ?_⟩
    ext a s
    exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) (res x n a s) fun he => hn ⟨n, a, s, he⟩

end HigherToposTheory.WielandTower.GridTest
