module

public import HigherToposTheory.Chapter7.WielandFreeTestEvaluation
public import HigherToposTheory.Chapter7.WielandFreeTestDiagonal
public import HigherToposTheory.Chapter7.WielandTwoRankRank
import HigherToposTheory.Chapter7.WielandTwoRankSpan
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Rank of positive pointed cohomology from finite cycles

For the unshifted comparison in HTT Warning 7.2.2.31, the diagonal identity
forces all two-by-two minors of evaluation on finite cycles to vanish.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Under the kernel condition, injective evaluation on finite cycles bounds
the rank by one in each positive degree, even for infinite simplicial sets. -/
theorem rank_bound (E : Evaluated x) (hk : E.R.Kernel) (n : ℕ)
    (hi : Function.Injective (ev x n)) : Module.rank (ZMod 2) (PointH x (n + 1)) ≤ 1 := by
  refine TwoRank.rank_source (ev x n) (TwoRank.one_generator _ ?_) hi
  intro a b s t
  obtain ⟨p, rfl⟩ := a.eq_homotopyClass
  obtain ⟨q, rfl⟩ := b.eq_homotopyClass
  have hp := (pointedMapEquiv x _ p).property
  have hq := (pointedMapEquiv x _ q).property
  simpa only [← ev_rep p.map hp, ← ev_rep q.map hq] using!
    diagonal E hk s t p.map q.map hp hq

end HigherToposTheory.WielandTower.FreeTest
