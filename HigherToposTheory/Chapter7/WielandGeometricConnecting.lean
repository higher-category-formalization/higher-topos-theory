module

public import HigherToposTheory.Chapter7.WielandConnectingMap
public import HigherToposTheory.Chapter7.WielandLoopUnitCochain

/-!
# The connecting map out of the shifted product

Represent each shifted generator by its loop cylinder, then include the
resulting loop in the specified fiber. This is a map of simplicial sets
before applying the cyclic nerve test.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)
    {X V : SSet.{0}} {p : V ⟶ X} {x : X _⦋0⦌} {v : V _⦋0⦌}
    {f : X ⟶ gem (generatorDegree M (s + 1) (s + t))}
    (e : FiberStep p f x v (gemPoint _))

/-- The shifted product maps to the actual stage of the tower. -/
def geometricConnecting : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶ V :=
  shiftLoopUnit _ _ (loopUnit_degrees M s t) ≫ e.connectMap

theorem geometricConnecting_point :
    (geometricConnecting M s t e).app _ (gemPoint _) = v :=
  (congrArg (e.connectMap.app _) (shiftLoopUnit_point _ _ (loopUnit_degrees M s t))).trans
    e.connectMap_point

/-- On cochains the geometric connecting map induces the given connecting class. -/
theorem push_geometricConnecting
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    pushClass (geometricConnecting M s t e) (geometricConnecting_point M s t e)
      ((cyclicDetection M (s + 1) (s + 1 + t)).symm a) =
      e.connect b2 (loopCochain M s t a) := by
  exact (pushClass_comp _ (shiftLoopUnit_point _ _ (loopUnit_degrees M s t))
    e.connectMap e.connectMap_point
    ((cyclicDetection M (s + 1) (s + 1 + t)).symm a)).symm.trans
      ((congrArg (pushClass e.connectMap e.connectMap_point)
        (push_loopUnit_cochain M s t a)).trans (e.push_connectMap b2 _))

end HigherToposTheory.WielandTower
