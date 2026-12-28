module

public import HigherToposTheory.Chapter7.WielandConnectingMap
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Transport of a family comparison to a chosen fiber step

For HTT Warning 7.2.2.31, the comparison on the canonical mapping fiber
must hold on the chosen tower stage for the entire family of loops.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X V Y Z W : SSet.{0}} {p : V ⟶ X} {f : X ⟶ Y}
    {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌} {w : W _⦋0⦌}

/-- Pull a pointed attachment back along the stage isomorphism. Its inverse
in the connecting map cancels, preserving the given relative cylinder. -/
theorem FiberStep.transfer_family (e : FiberStep p f x v y)
    (z : Z _⦋0⦌) (u : Z ⟶ loopFiber y) (r : Z ⟶ W)
    (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ W)
    (hq : q.app _ (fiberPoint f x y e.pointed) = w)
    (h : RelCylinder (.ofSimplex z) ((u ≫ loopInclusion f x y e.pointed) ≫ q) r) :
    ∃ a : V ⟶ W, a.app _ v = w ∧ RelCylinder (.ofSimplex z) ((u ≫ e.connectMap) ≫ a) r := by
  refine ⟨e.iso.hom ≫ q, (congrArg (q.app _) e.point).trans hq, ?_⟩
  simpa only [FiberStep.connectMap, Category.assoc, Iso.inv_hom_id_assoc] using h

end HigherToposTheory.WielandTower
