module

public import HigherToposTheory.Chapter7.WielandCyclicPullProduct
public import HigherToposTheory.Chapter7.WielandLoopInclusion
public import HigherToposTheory.Chapter7.WielandStartTowerSeed

/-!
# Cyclic maps into the first Wieland mapping fiber

For HTT Warning 7.2.2.31, bounded pointed cohomology makes the initial
comparison strictly constant on the cyclic nerve. Its lift therefore
factors through the loops of the first attaching product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Restrict the first lift along a pointed cyclic map and retain its loop coordinate. -/
theorem factor (a : PMap b2 x) (D : ℕ) (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k))
    {t : ℕ} (R : StartTower.Seed x t) :
    ∃ l : B2 ⟶ loopFiber (gemPoint (generatorDegree (StartTower.input x t) 1 (0 + t))),
      l.app _ b2 = loopPoint _ ∧ l ≫ loopInclusion R.q _ _ R.hq.point = a.map ≫ R.b.map := by
  refine exists_loop_factor R.q _ _ R.hq.point b2 (a.map ≫ R.b.map) ?_ ?_
  · exact (pointedMapEquiv _ _ (a.comp R.b (by simp))).property
  · rw [Category.assoc, R.over]
    exact product a D h R.j

end HigherToposTheory.WielandTower.CyclicPull
