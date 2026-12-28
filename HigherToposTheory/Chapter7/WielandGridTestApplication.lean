module

public import HigherToposTheory.Chapter7.WielandGridCycleApplication
public import HigherToposTheory.Chapter7.WielandGridTestTransfer
public import HigherToposTheory.Chapter7.WielandGridTestSupport
public import HigherToposTheory.Chapter7.WielandGridTestFaithful
public import HigherToposTheory.Chapter7.WielandGridTestCup
public import HigherToposTheory.Chapter7.WielandTwoRankSpan
public import HigherToposTheory.Chapter7.WielandTwoRankRank
public import HigherToposTheory.Chapter7.WielandSeedKernelKernel

/-!
# Spherical evaluations of the unshifted comparison

Testing the external product on all pairs of spherical simplices forces
positive-degree evaluations to be supported in at most one degree. Within
that degree, the same argument bounds the rank by one.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridTest

open GridCycle SeedKernel SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌} (E : Evaluated x)

/-- Different degrees cannot both have a nonzero spherical evaluation. -/
theorem off_diagonal (hk : E.R.Kernel) (n m : ℕ) (hne : n ≠ m)
    (s : Sp x n) (t : Sp x m) (p : X ⟶ EM (n+1)) (q : X ⟶ EM (m+1))
    (hp : p.app _ x = zeroVertex (ZMod 2) (n+1))
    (hq : q.app _ x = zeroVertex (ZMod 2) (m+1)) :
    emEval p s.val * emEval q t.val = 0 := by
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨L, hL⟩ := detector s.property t.property w
  have h := congrArg L (external_rep E hk p q hp hq)
  rw [hL, hL, forward, unequal (Nat.succ_ne_succ_iff.mpr hne)] at h
  exact h

/-- In equal degrees, every two-by-two minor vanishes. -/
theorem diagonal (hk : E.R.Kernel) {n : ℕ} (s t : X _⦋n+1⦌)
    (hs : Sphere x s) (ht : Sphere x t) (p q : X ⟶ EM (n+1))
    (hp : p.app _ x = zeroVertex (ZMod 2) (n+1))
    (hq : q.app _ x = zeroVertex (ZMod 2) (n+1)) :
    emEval p s * emEval q t = emEval p t * emEval q s := by
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨L, hL⟩ := detector hs ht w
  have h := congrArg L (external_rep E hk p q hp hq)
  rw [hL, hL, forward, GridCycle.reverse] at h
  exact h

/-- Generation at the first fiber forces one possible positive degree
and bounds both the spherical rank and, for reduced inputs, the full rank. -/
theorem necessary (hg : E.Generated) :
    (∃ k : ℕ, ∀ n : ℕ, n ≠ k → res x n = 0) ∧
    ∀ n : ℕ, Module.rank (ZMod 2) (LinearMap.range (res x n)) ≤ 1 ∧
      (Subsingleton (X _⦋n⦌) → Module.rank (ZMod 2) (PointH x (n+1)) ≤ 1) := by
  have hk := E.kernel_iff.mpr hg
  refine ⟨support (off_diagonal E hk), fun n => ?_⟩
  have h := TwoRank.one_generator (res x n) (transfer (diagonal E hk))
  exact ⟨TwoRank.rank_bound _ h, fun hl => TwoRank.rank_source _ h (faithful hl)⟩

end HigherToposTheory.WielandTower.GridTest
