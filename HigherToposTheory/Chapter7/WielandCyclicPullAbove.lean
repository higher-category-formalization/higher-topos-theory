module

public import HigherToposTheory.Chapter7.WielandCyclicPullRigid
import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Cyclic pullback in a vanishing degree

For the Wieland tower in HTT Warning 7.2.2.31, rigidity on the cyclic nerve
turns vanishing of a pointed cohomology class into equality of cocycles.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- If pointed cohomology vanishes in degree `n`, every pointed cocycle in
that degree pulls back to the zero map on the order-two cyclic nerve. -/
theorem above (a : PMap b2 x) (h : Subsingleton (PointH x n)) (f : X ⟶ EM n)
    (hf : f.app _ x = zeroVertex (ZMod 2) n) : a.map ≫ f = emZero n := by
  apply strict_zero _ ((congrArg (f.app _) (pointedMapEquiv _ _ a).property).trans hf)
  change pointPullLinear a n (pointRep x f hf) = 0
  rw [h.elim (pointRep x f hf) 0, map_zero]

end HigherToposTheory.WielandTower.CyclicPull
