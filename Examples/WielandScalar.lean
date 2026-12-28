module

import HigherToposTheory.Chapter7.WielandScalarBase
import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Starting bits in individual alternating cup coefficients

At the point both factors start at vertex zero. On the triangle the
Alexander–Whitney edges start at vertices zero and one respectively.
For cup-one on the edge both factors see the whole edge.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight

open SimplicialSteenrod SimplicialEilenbergMacLane

example (x y : ZMod 2) : coeff 0 0 0 0 rfl x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  rw [coeff, cupKFun_zero_eq_awCup, alt, alt]
  fin_cases x <;> fin_cases y <;> decide

example (x y : ZMod 2) : coeff 2 0 1 1 rfl x y = if x = 0 ∧ y = 1 then 1 else 0 := by
  rw [coeff, cupKFun_zero_eq_awCup, alt, alt]
  fin_cases x <;> fin_cases y <;> decide

example (x y : ZMod 2) : coeff 1 1 1 1 rfl x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  have face (S : Finset (Fin (1 + 1))) (h : S.card = 1 + 1) :
      faceOfFinset S h = 𝟙 ⦋1⦌ := by
    ext i
    exact congrArg Fin.val (congrFun (S.orderEmbOfFin h).strictMono.eq_id i)
  simp only [coeff, cupKFun, Category.comp_id, face, alt]
  fin_cases x <;> fin_cases y <;> decide

end HigherToposTheory.WielandTower.ShuffleWeight
