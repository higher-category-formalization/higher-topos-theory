module

public import HigherToposTheory.Chapter7.WielandGridTestCup
public import HigherToposTheory.Chapter7.WielandCycleProductData
import HigherToposTheory.Chapter7.WielandZeroTestPair
import HigherToposTheory.Chapter7.WielandZeroTestDirect

/-!
# Testing a positive-degree cycle against a vertex

For the unshifted comparison in HTT Warning 7.2.2.31, swapping the projections
preserves the external product class. On a cycle paired with a vertex, the
swapped product evaluates to zero on every summand.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.ZeroTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Under the kernel condition, a finite positive-dimensional cycle and a
vertex cannot both detect nonzero pointed classes in their respective degrees. -/
theorem mixed (E : Evaluated x) (hk : E.R.Kernel)
    (s : Finset (X _⦋n + 1⦌)) (hs : CycleProduct.Closed s) (v : X _⦋0⦌)
    (p : X ⟶ EM (n + 1)) (q : X ⟶ EM 0)
    (hp : p.app _ x = zeroVertex (ZMod 2) (n + 1)) (hq : q.app _ x = zeroVertex (ZMod 2) 0) :
    (∑ i ∈ s, emEval p i) * emEval q v = 0 := by
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨L, hL⟩ := paired s hs v w
  have h := congrArg L (GridTest.external_rep E hk p q hp hq)
  rw [hL, hL] at h
  simpa only [direct, swapped, Finset.sum_const_zero, ← Finset.sum_mul] using h

end HigherToposTheory.WielandTower.ZeroTest
