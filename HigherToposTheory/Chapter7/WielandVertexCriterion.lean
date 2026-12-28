module

public import HigherToposTheory.Chapter7.WielandVertexBoundary
public import HigherToposTheory.Chapter7.WielandVertexDifference

/-!
# Detection of natural boundaries at the point
-/

public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

/-- Two degree-zero natural operations differ by a boundary exactly when
they agree on the sole vertex of the point. -/
theorem pt_eq_iff (x y : R ⟶ complex.X 0) :
    pt x = pt y ↔ ∃ z : R ⟶ complex.X 1, z ≫ complex.d 1 0 = x + y :=
  ⟨difference x y, fun ⟨z, hz⟩ => pt_eq_of_boundary x y z hz⟩

end HigherToposTheory.WielandTower.FourOp.Primitive
