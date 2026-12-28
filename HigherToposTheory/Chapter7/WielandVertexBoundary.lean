module

public import HigherToposTheory.Chapter7.WielandVertexPoint
public import HigherToposTheory.Chapter7.WielandModelFour

/-!
# Point evaluation of boundaries of four-output operations
-/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

/-- At the point the collapse is the identity, so its positive-degree support
calculation kills the degree-one value of every homotopy. -/
theorem pt_boundary (z : R ⟶ complex.X 1) : pt (z ≫ complex.d 1 0) = 0 := by
  have h := output_supported ⦋0⦌ 0
  rw [show collapse ⦋0⦌ = 𝟙 _ from Subsingleton.elim _ _, Tmap_id,
    HomologicalComplex.id_f] at h
  let a : Obj 1 := z (1 : ZMod 2)
  have e : a.val ⦋0⦌ 0 = 0 := by
    rw [← Category.comp_id (a.val ⦋0⦌ 0), h, comp_zero]
  rw [complex_d]
  change gen 0 ≫ (diff 0 a).val ⦋0⦌ 0 = 0
  rw [diff_val, bd, lower, add_zero (_ ≫ _), e, zero_comp, comp_zero]

/-- Over the field of two elements the difference of two operations is their sum. -/
theorem pt_eq_of_boundary (x y : R ⟶ complex.X 0) (z : R ⟶ complex.X 1)
    (hz : z ≫ complex.d 1 0 = x + y) : pt x = pt y := by
  have h := pt_boundary z
  rw [hz, pt_add] at h
  exact add_right_cancel (h.trans (ZModModule.add_self (pt y)).symm)

end HigherToposTheory.WielandTower.FourOp.Primitive
