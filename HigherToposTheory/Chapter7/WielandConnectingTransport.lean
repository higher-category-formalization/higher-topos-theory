module

public import HigherToposTheory.Chapter7.WielandConnectingAction
import all HigherToposTheory.Chapter7.WielandConnectingAction

/-!
# Connecting coefficients at a specified tower stage

For the generator comparison in HTT Warning 7.2.2.31, the attaching map
is defined on a mapping fiber while the connecting class lives on the
chosen tower stage. The pointed stage isomorphism relates the two.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- An attaching map agreeing with the fiber map under the stage isomorphism
reads the same loop coefficient on the transported connecting class. -/
theorem ConnectingAction.transfer {X V Y : SSet.{0}} {ι : Type}
    {p : V ⟶ X} {f : X ⟶ Y} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}
    (e : FiberStep p f x v y) {d E : ι → ℕ} {g : Y ⟶ gem d}
    {hg : g.app _ y = gemPoint d} {q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E}
    {hq : q.app _ (fiberPoint f x y e.pointed) = gemPoint E}
    (h : ConnectingAction f x y e.pointed d g hg q hq)
    (r : V ⟶ gem E) (hr : r.app _ v = gemPoint E) (he : e.iso.hom ≫ q = r)
    (l : PClass b2 (loopPoint y)) (a : PositiveTuple (fun i => d i - 1))
    (hl : pushClass (loopMap g _ _ hg) (loopMap_point g _ _ hg) l = cyclicLoopClass d a)
    (i : ι) : (cyclicClassEquiv E (pushClass r hr (e.connect b2 l)) i).val = (a i).val := by
  rw [← pointedEquiv_proj b2 e.iso e.point q hq r hr he, FiberStep.connect,
    Equiv.apply_symm_apply]
  exact h l a hl i

end HigherToposTheory.WielandTower
