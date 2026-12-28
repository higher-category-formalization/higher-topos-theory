module

public import HigherToposTheory.Chapter7.WielandLoopMap
public import HigherToposTheory.Chapter7.WielandPointedIso
import HigherToposTheory.Chapter7.WielandLoopNaturality
import HigherToposTheory.Chapter7.WielandLoopRepresent

/-!
# Transport of based loops along pointed isomorphisms

For the first attachment in the tower of HTT Warning 7.2.2.31, a loop class
in the product model of the initial stage must lift to the stage itself.
Evaluation on cylinders detects the two functoriality laws needed for this lift.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

variable {W X Y Z : SSet.{0}}

/-- The identity fixes every based loop. -/
theorem loopMap_id (x : X _⦋0⦌) : loopMap (𝟙 X) x x rfl = 𝟙 (loopFiber x) := by
  apply loopOfCylinder_ext x
  simpa only [Category.id_comp, Category.comp_id] using
    loopMap_loopEval (𝟙 X) x x rfl (𝟙 (loopFiber x))

variable {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}

/-- Successive pointed maps act on loops by their composite. -/
theorem loopMap_comp (f : X ⟶ Y) (hf : f.app _ x = y) (g : Y ⟶ Z) (hg : g.app _ y = z) :
    loopMap f x y hf ≫ loopMap g y z hg =
      loopMap (f ≫ g) x z ((congrArg (g.app _) hf).trans hg) := by
  apply loopOfCylinder_ext z
  rw [loopMap_loopEval, ← Category.assoc, ← Category.id_comp (loopMap f x y hf),
    loopMap_loopEval, Category.assoc, Category.assoc,
    ← Category.id_comp (loopMap (f ≫ g) x z _), loopMap_loopEval]

/-- Successive pushes of a based loop class agree with the push along the composite. -/
theorem pushLoop_comp {w : W _⦋0⦌} (f : X ⟶ Y) (hf : f.app _ x = y)
    (g : Y ⟶ Z) (hg : g.app _ y = z) (a : PClass w (loopPoint x)) :
    pushClass (loopMap g y z hg) (loopMap_point g y z hg)
      (pushClass (loopMap f x y hf) (loopMap_point f x y hf) a) =
    pushClass (loopMap (f ≫ g) x z ((congrArg (g.app _) hf).trans hg))
      (loopMap_point _ _ _ _) a := by
  simp only [pushClass_comp, loopMap_comp]

/-- A pointed isomorphism lifts every based loop class from any pointed source. -/
theorem pushLoop_iso_surjective (z : Z _⦋0⦌) (e : X ≅ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (he : e.hom.app _ x = y) :
    Function.Surjective (pushClass (x := z) (loopMap e.hom x y he)
      (loopMap_point e.hom x y he)) := by
  have hi : e.inv.app _ y = x := by rw [← he, e.hom_inv_id_app_apply]
  let E : loopFiber x ≅ loopFiber y :=
    { hom := loopMap e.hom x y he
      inv := loopMap e.inv y x hi
      hom_inv_id := by simp only [loopMap_comp, e.hom_inv_id, loopMap_id]
      inv_hom_id := by simp only [loopMap_comp, e.inv_hom_id, loopMap_id] }
  exact (pointedEquiv z E (loopMap_point e.hom x y he)).surjective

end HigherToposTheory.WielandTower
