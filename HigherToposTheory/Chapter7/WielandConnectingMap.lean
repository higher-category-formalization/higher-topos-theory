module

public import HigherToposTheory.Chapter7.WielandStageExact

/-!
# The connecting map of a specified fiber step

The geometric comparison in the Massey–Peterson tower uses a map from the
loop space to the chosen stage. Its action on pointed classes recovers the
connecting function used in the exactness criterion.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FiberStep

variable {U V Y Z : SSet.{0}} {u : U _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}
    {p : V ⟶ U} {f : U ⟶ Y} (e : FiberStep p f u v y)

/-- Include loops into the mapping fiber and transport them to the chosen stage. -/
def connectMap : loopFiber y ⟶ V :=
  loopInclusion f u y e.pointed ≫ e.iso.inv

/-- The constant loop maps to the specified vertex of the stage. -/
theorem connectMap_point : e.connectMap.app _ (loopPoint y) = v := by
  rw [connectMap, NatTrans.comp_app_apply, loopInclusion_point,
    ← e.point, e.iso.hom_inv_id_app_apply]

/-- The connecting map induces the connecting function on pointed classes. -/
theorem push_connectMap (z : Z _⦋0⦌) (a : PClass z (loopPoint y)) :
    pushClass e.connectMap e.connectMap_point a = e.connect z a :=
  have hi : e.iso.inv.app _ (fiberPoint f u y e.pointed) = v := by
    rw [← e.point, e.iso.hom_inv_id_app_apply]
  (pushClass_comp _ (loopInclusion_point f u y e.pointed) e.iso.inv hi a).symm

end HigherToposTheory.WielandTower.FiberStep
