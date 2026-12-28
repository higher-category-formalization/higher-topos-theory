module

public import HigherToposTheory.Chapter7.WielandFreeTestPairing
public import HigherToposTheory.Chapter7.WielandGridTestCup
import HigherToposTheory.Chapter7.WielandCycleProductApplication
import HigherToposTheory.Chapter7.WielandCycleProductForward
import HigherToposTheory.Chapter7.WielandCycleProductReverse

/-!
# Evaluation on two finite cycles in the same degree

Evaluate the external cup symmetry on the shuffle product of the given
cycles. Only their supports need to be finite.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.FreeTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- The kernel condition forces the evaluation minor on any two finite cycles
of the same positive degree to vanish. -/
theorem diagonal (E : Evaluated x) (hk : E.R.Kernel) (s t : Cycles X n)
    (p q : X ⟶ EM (n + 1)) (hp : p.app _ x = zeroVertex (ZMod 2) (n + 1))
    (hq : q.app _ x = zeroVertex (ZMod 2) (n + 1)) :
    (∑ i ∈ s.val, emEval p i) * (∑ i ∈ t.val, emEval q i) =
      (∑ i ∈ t.val, emEval p i) * (∑ i ∈ s.val, emEval q i) := by
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨D, hD⟩ := CycleProduct.detector s.val t.val s.property t.property w
  have h := congrArg D (GridTest.external_rep E hk p q hp hq)
  rwa [hD, hD, CycleProduct.forward, CycleProduct.reverse] at h

end HigherToposTheory.WielandTower.FreeTest
