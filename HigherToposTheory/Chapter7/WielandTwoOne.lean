module

public import HigherToposTheory.Chapter7.WielandTwoFormula
import HigherToposTheory.Chapter7.WielandOneFaces

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The first square of a degree-two cochain pairs faces whose omitted vertices
have the same parity in a tetrahedron. -/
theorem one_two {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋3⦌ ⟶ m) :
    steenrodSqFun 1 2 c β =
      triVal c β 0 2 3 * triVal c β 0 1 2 + triVal c β 0 1 3 * triVal c β 1 2 3 := by
  rw [sqOne_faces, sameParityPairs]
  simp [Finset.sum_filter, Fin.sum_univ_succ]
  rw [add_comm, mul_comm (c (SimplexCategory.δ 0 ≫ β))]
  simp [triVal]
  congr 5 <;> ext i <;> fin_cases i <;> rfl

end HigherToposTheory.WielandTower
