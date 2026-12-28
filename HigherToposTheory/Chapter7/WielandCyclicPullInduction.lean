module

public import HigherToposTheory.Chapter7.WielandCyclicPullAbove
public import HigherToposTheory.Chapter7.WielandCyclicPullSquare
public import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Cyclic pullback into bounded targets

For HTT Warning 7.2.2.31, the top square doubles each positive degree.
Iterating it reaches a degree above the cohomological bound, and reflection
on the cyclic nerve gives strict vanishing in the original degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Every pointed mod-two cocycle on a target with bounded pointed cohomology
pulls back to zero along any pointed map from the order-two cyclic nerve. -/
theorem vanish (a : PMap b2 x) (D : ℕ) (h : ∀ k : ℕ, D < k → Subsingleton (PointH x k))
    (n : ℕ) (f : X ⟶ EM n) (hf : f.app _ x = zeroVertex (ZMod 2) n) :
    a.map ≫ f = emZero n := by
  by_cases hn : D < n
  · exact above a (h n hn) f hf
  by_cases hz : n = 0
  · subst n
    apply pointed_zero
    have ha : a.map.app _ b2 = x := (pointedMapEquiv _ _ a).property
    change f.app _ (a.map.app _ b2) = _
    rw [ha, hf]
  apply top_reflect
  rw [Category.assoc]
  apply vanish a D h (n + n)
  change (steenrodSq n n).app _ (f.app _ x) = _
  rw [hf, steenrodSq_point]
termination_by D + 1 - n
decreasing_by omega

end HigherToposTheory.WielandTower.CyclicPull
