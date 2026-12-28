module

public import HigherToposTheory.Chapter7.WielandSumTestApplication
public import HigherToposTheory.Chapter7.WielandVertexMixEval
import HigherToposTheory.Chapter7.WielandSumFiberPull
import HigherToposTheory.Chapter7.WielandVertexMixProduct

/-!
# Degree-zero minors in the unshifted comparison

For HTT Warning 7.2.2.31, testing the external product at a pair of vertices
gives the minor identity used to bound the rank of pointed degree-zero cohomology.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.ZeroTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Under the kernel condition, all two-by-two minors of vertex evaluation vanish. -/
theorem minor (E : Evaluated x) (hk : E.R.Kernel) (a b : PointH x 0) (u v : X _⦋0⦌) :
    VertexMix.ev a u * VertexMix.ev b v = VertexMix.ev a v * VertexMix.ev b u := by
  let w : (X ⊗ X) _⦋0⦌ := (u, v)
  have h := congrArg (fun c => VertexMix.ev c w) (SumTest.external E hk a b)
  erw [VertexMix.ev_product, VertexMix.ev_product, SumFiber.ev_pull, SumFiber.ev_pull,
    SumFiber.ev_pull, SumFiber.ev_pull] at h
  exact h

end HigherToposTheory.WielandTower.ZeroTest
