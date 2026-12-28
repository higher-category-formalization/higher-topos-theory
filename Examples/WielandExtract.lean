module

import HigherToposTheory.Chapter7.WielandExtractFormula

/-!
# Extracting entries from symmetric triangular sums

The coefficient rows for (4, 3) and (8, 7) reduce modulo two to
(0, 0, 1) and (0, 0, 1, 1, 1). In the second example all three
surviving entries equal one.
-/

namespace HigherToposTheory.WielandTower.Extract

open WielandUnstableSquares

example :
    let T : ℕ → ZMod 2 := fun s => if s = 0 ∨ 2 ≤ s ∧ s ≤ 4 then 1 else 0
    T 2 = T 3 ∧ T 3 = 1 := by
  intro T
  have ht : ∀ s, 5 < s → T s = 0 := by
    intro s hs
    apply ite_eq_right
    omega
  have hz : ∀ u ≤ 5, 5 - 3 + 2 * u < 4 → T (5 - u) = 0 := by
    intro u hu h
    apply ite_eq_right
    omega
  have hs : Symmetric T 4 3 5 := by
    intro j hj
    interval_cases j <;> decide
  refine ⟨(formula T 4 3 5 (by decide) (by decide) ht hz hs).trans ?_, by decide⟩
  have hc : ∀ u : Fin 3, ((3 - u.val - 1).choose (4 - 2 * u.val) : ZMod 2) =
      ![0, 0, 1] u := by
    intro u
    fin_cases u <;> decide
  simp only [hc]
  rw [Fin.sum_univ_three]
  simp

example :
    let T : ℕ → ZMod 2 := fun s => if s ≤ 1 ∨ s = 4 ∨ 7 ≤ s ∧ s ≤ 9 then 1 else 0
    T 4 = T 9 + T 8 + T 7 ∧ T 9 = 1 ∧ T 8 = 1 ∧ T 7 = 1 := by
  intro T
  have ht : ∀ s, 11 < s → T s = 0 := by
    intro s hs
    apply ite_eq_right
    omega
  have hz : ∀ u ≤ 11, 11 - 7 + 2 * u < 8 → T (11 - u) = 0 := by
    intro u hu h
    apply ite_eq_right
    omega
  have hs : Symmetric T 8 7 11 := by
    intro j hj
    interval_cases j <;> decide
  refine ⟨(formula T 8 7 11 (by decide) (by decide) ht hz hs).trans ?_, by decide⟩
  have hc : ∀ u : Fin 5, ((7 - u.val - 1).choose (8 - 2 * u.val) : ZMod 2) =
      ![0, 0, 1, 1, 1] u := by
    intro u
    fin_cases u <;> decide
  simp only [hc]
  rw [Fin.sum_univ_five]
  simp

end HigherToposTheory.WielandTower.Extract
