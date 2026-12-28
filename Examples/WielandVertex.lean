module

import HigherToposTheory.Chapter7.WielandVertexBoundary

/-!
# Changing a four-output operation by two independent boundaries
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

-- The sum of the two homotopies witnesses the difference of the perturbed maps.
example (x : R ⟶ complex.X 0) (u v : R ⟶ complex.X 1) :
    pt (x + u ≫ complex.d 1 0) = pt (x + v ≫ complex.d 1 0) := by
  apply pt_eq_of_boundary _ _ (u + v)
  rw [Preadditive.add_comp, add_add_add_comm x, ZModModule.add_self, zero_add]

end HigherToposTheory.WielandTower.FourOp.Primitive
