module

public import HigherToposTheory.Chapter7.WielandClassCalculus

/-!
# Pointed isomorphisms in the Wieland tower

A pointed identification of a successor stage with a mapping path fiber
transports pointed homotopy classes and intertwines the two projections.
The argument works for any pointed simplicial isomorphism.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}} (z : Z _⦋0⦌)

private theorem pushClass_cancel {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app _ x = y) (g : Y ⟶ X) (hg : g.app _ y = x)
    (h : f ≫ g = 𝟙 X) (a : PClass z x) :
    pushClass g hg (pushClass f hf a) = a := by
  rw [pushClass_comp]
  obtain ⟨b, rfl⟩ := a.eq_homotopyClass
  rw [pushClass_mk]
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  change b.map ≫ (f ≫ g) = b.map
  rw [h, Category.comp_id]

variable (e : X ≅ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (he : e.hom.app _ x = y)

/-- Transport pointed classes by postcomposition with a pointed isomorphism. -/
def pointedEquiv : PClass z x ≃ PClass z y :=
  have hi : e.inv.app _ y = x := by rw [← he, e.hom_inv_id_app_apply]
  { toFun := pushClass e.hom he
    invFun := pushClass e.inv hi
    left_inv := by exact pushClass_cancel z e.hom he e.inv hi e.hom_inv_id
    right_inv := by exact pushClass_cancel z e.inv hi e.hom he e.inv_hom_id }

/-- Forward transport is pointed postcomposition. -/
theorem pointedEquiv_apply (a : PClass z x) :
    pointedEquiv z e he a = pushClass e.hom he a := rfl

/-- A commuting triangle of pointed maps still commutes on transported classes. -/
theorem pointedEquiv_proj {W : SSet.{0}} {w : W _⦋0⦌}
    (p : Y ⟶ W) (hp : p.app _ y = w) (q : X ⟶ W) (hq : q.app _ x = w)
    (eq : e.hom ≫ p = q) (a : PClass z x) :
    pushClass p hp (pointedEquiv z e he a) = pushClass q hq a := by
  subst q
  exact pushClass_comp e.hom he p hp a

end HigherToposTheory.WielandTower
