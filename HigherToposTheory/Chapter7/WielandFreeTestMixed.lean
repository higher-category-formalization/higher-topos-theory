module

public import HigherToposTheory.Chapter7.WielandFreeTestPairing
public import HigherToposTheory.Chapter7.WielandGridTestCup
import HigherToposTheory.Chapter7.WielandCycleProductApplication
import HigherToposTheory.Chapter7.WielandCycleProductForward
import HigherToposTheory.Chapter7.WielandCycleProductUnequal

/-! # Finite cycle evaluations in distinct degrees

For the unshifted comparison in HTT Warning 7.2.2.31, swapping the
projections preserves the external product class but makes its evaluation
on a product of cycles of unequal dimensions vanish.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.FreeTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n m : ℕ}

/-- Under the kernel condition, finite cycles in distinct positive degrees
cannot both detect nonzero pointed classes. -/
theorem mixed (E : Evaluated x) (hk : E.R.Kernel) (hne : n ≠ m)
    (s : Cycles X n) (t : Cycles X m) (p : X ⟶ EM (n+1)) (q : X ⟶ EM (m+1))
    (hp : p.app _ x = zeroVertex (ZMod 2) (n+1))
    (hq : q.app _ x = zeroVertex (ZMod 2) (m+1)) :
    (∑ i ∈ s.val, emEval p i) * (∑ i ∈ t.val, emEval q i) = 0 := by
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨L, hL⟩ := CycleProduct.detector s.val t.val s.property t.property w
  have h := congrArg L (GridTest.external_rep E hk p q hp hq)
  rw [hL, hL, CycleProduct.forward,
    CycleProduct.unequal s.val t.val (Nat.succ_ne_succ_iff.mpr hne)] at h
  exact h

end HigherToposTheory.WielandTower.FreeTest
