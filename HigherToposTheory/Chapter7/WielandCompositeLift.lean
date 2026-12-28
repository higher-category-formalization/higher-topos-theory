module

public import HigherToposTheory.Chapter7.WielandLoopCongruence
import HigherToposTheory.Chapter7.WielandPointedLoopIso

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

/-- In the tower comparison for HTT Warning 7.2.2.31, a loop class in the image of
a map pointed homotopic to a composite lifts through the second factor. -/
theorem loopLift_of_composite {W X Y Z : SSet.{0}}
    {w : W _⦋0⦌} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (p : X ⟶ Y) (hp : p.app _ x = y) (r : Y ⟶ Z) (hr : r.app _ y = z)
    (q : X ⟶ Z) (hq : q.app _ x = z) (h : RelCylinder (.ofSimplex x) (p ≫ r) q)
    (a : PClass w (loopPoint x)) {b : PClass w (loopPoint z)}
    (ha : pushClass (loopMap q x z hq) (loopMap_point q x z hq) a = b) :
    ∃ l : PClass w (loopPoint y),
      pushClass (loopMap r y z hr) (loopMap_point r y z hr) l = b := by
  refine ⟨pushClass (loopMap p x y hp) (loopMap_point p x y hp) a, ?_⟩
  rw [pushLoop_comp]
  exact (pushLoop_of_relCylinder (f := p ≫ r) (x := x)
    ((congrArg (r.app _) hp).trans hr) hq h a).trans ha

end HigherToposTheory.WielandTower
