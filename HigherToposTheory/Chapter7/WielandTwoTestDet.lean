module

public import HigherToposTheory.Chapter7.WielandSumTestApplication
public import HigherToposTheory.Chapter7.WielandSquareProbeApplication
public import HigherToposTheory.Chapter7.WielandTwoTestPull

/-!
# A determinant condition for the unshifted comparison

For HTT Warning 7.2.2.31, the kernel condition forces the evaluation
matrix of two pointed degree-two classes on two spherical simplices
to have zero determinant.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel SimplicialEilenbergMacLane

/-- The two products in the determinant agree under the kernel condition. -/
theorem scalar {X : SSet.{0}} {x : X _⦋0⦌} {s t : X _⦋2⦌}
    (E : Evaluated x) (hk : E.R.Kernel)
    (hs : SquareProbe.Spherical x s) (ht : SquareProbe.Spherical x t)
    (p q : X ⟶ EM 2) (hp : p.app _ x = zeroVertex (ZMod 2) 2)
    (hq : q.app _ x = zeroVertex (ZMod 2) 2) :
    emEval p s * emEval q t = emEval p t * emEval q s := by
  by_contra h
  apply SquareProbe.distinguish hs ht p q q p hp hq hq hp h
  have he := SumTest.external E hk (pointRep x p hp) (pointRep x q hq)
  rw [pull_left p hp, pull_right q hq, pull_right p hp, pull_left q hq] at he
  exact he

end HigherToposTheory.WielandTower.TwoTest
