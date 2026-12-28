module

public import HigherToposTheory.Chapter7.WielandFirstAttachment

/-!
# Reading a map on the connecting classes of a mapping fiber

The source is the actual fiber, and the comparison is with the loop of a
specified outgoing map. The target degrees may be presented separately,
so that the resolution can use its own indexing of the shifted products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {X Y : SSet.{0}} {ι : Type}

/-- Reading the connecting class after the attachment gives precisely the
coefficients of its image under the loop of the outgoing map. -/
def ConnectingAction (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (d : ι → ℕ) (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d)
    {E : ι → ℕ} (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E)
    (hq : q.app _ (fiberPoint f x y hf) = gemPoint E) : Prop :=
  ∀ (l : PClass b2 (loopPoint y)) (a : PositiveTuple (fun i => d i - 1)),
    pushClass (loopMap g _ _ hg) (loopMap_point g _ _ hg) l = cyclicLoopClass d a →
    ∀ i, (cyclicClassEquiv E (pushClass q hq
      (pushClass (loopInclusion f x y hf) (loopInclusion_point f x y hf) l)) i).val = (a i).val

end HigherToposTheory.WielandTower
