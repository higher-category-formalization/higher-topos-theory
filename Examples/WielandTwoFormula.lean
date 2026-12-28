module

import HigherToposTheory.Chapter7.WielandTwoFormula

/-!
# A nonzero degree-five correction

Take the coboundary of the indicator of the edges between even vertices
of the standard 5-simplex. The face 345 kills the first eight summands
of the correction, and the faces 012, 045 and 234 give the last term.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private def evenEdge (α : ⦋1⦌ ⟶ ⦋5⦌) : ZMod 2 :=
  if α.toOrderHom 0 ≠ α.toOrderHom 1 ∧
      (α.toOrderHom 0).val % 2 = 0 ∧ (α.toOrderHom 1).val % 2 = 0 then 1 else 0

private lemma evenEdge_normalized : IsNormalized (ZMod 2) evenEdge := by
  intro α hα
  apply ite_eq_right
  intro h
  apply hα
  rw [SimplexCategory.mono_iff_injective]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h.1 hij).elim
  · exact (h.1 hij.symm).elim
  · rfl

example : ∃ c : (⦋2⦌ ⟶ ⦋5⦌) → ZMod 2, IsNormalized (ZMod 2) c ∧ cobdry c = 0 ∧
    twoPrimitive c (𝟙 ⦋5⦌) ≠ 0 := by
  refine ⟨cobdry evenEdge, isNormalized_cobdry evenEdge_normalized, cobdry_cobdry _, ?_⟩
  have h345 : triVal (cobdry evenEdge) (𝟙 ⦋5⦌) 3 4 5 = 0 := by decide
  have h012 : triVal (cobdry evenEdge) (𝟙 ⦋5⦌) 0 1 2 = 1 := by decide
  have h045 : triVal (cobdry evenEdge) (𝟙 ⦋5⦌) 0 4 5 = 1 := by decide
  have h234 : triVal (cobdry evenEdge) (𝟙 ⦋5⦌) 2 3 4 = 1 := by decide
  simp [twoPrimitive, twoCorrection, h345, h012, h045, h234]

end HigherToposTheory.WielandTower
