module

public import HigherToposTheory.Chapter7.WielandPrimitiveSection

/-!
# Evaluating a natural four-output operation at the point
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

/-- The value of a degree-zero operation on the unique vertex of the standard point. -/
noncomputable def pt (z : R ⟶ complex.X 0) : R ⟶ (T ⦋0⦌).X 0 :=
  gen 0 ≫ (show Obj 0 from z (1 : ZMod 2)).val ⦋0⦌ 0

theorem pt_add (x y : R ⟶ complex.X 0) : pt (x + y) = pt x + pt y := by
  unfold pt
  exact Preadditive.comp_add _ _ _ _ _ _

theorem pt_zero : pt 0 = 0 := by
  unfold pt
  exact comp_zero

end HigherToposTheory.WielandTower.FourOp.Primitive
