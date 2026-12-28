module

import HigherToposTheory.Chapter7.WielandTriSum

/-!
# The left-two comparison for degree five and right index three

Here `m = 2` and the mirror sends `j` to `10 - j`. The leading term
contributes one, while the entry at index four vanishes.
-/

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

example :
    let T : ℕ → ZMod 2 := fun s => if s ≤ 2 ∨ s = 5 then 1 else 0
    (∀ s, 5 < s → T s = 0) ∧ TriSymmetry T 5 2 ∧
    ((3 - 1).choose 2 : ZMod 2) • T 5 = 1 ∧
    T 2 = T 4 + ((3 - 1).choose 2 : ZMod 2) • T 5 := by
  intro T
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro s hs
    apply ite_eq_right
    omega
  · intro j hj
    interval_cases j <;> decide

-- Changing only T 2 preserves the comparisons at 0 and 1, but loses the
-- comparison at 2 and the resulting left-two relation.
example :
    let T : ℕ → ZMod 2 := fun s => if s < 2 ∨ s = 5 then 1 else 0
    (∀ s, 5 < s → T s = 0) ∧
    (∀ j < 2, triSum T j = triSum T (10 - j)) ∧
    ¬ TriSymmetry T 5 2 ∧
    T 2 ≠ T 4 + ((3 - 1).choose 2 : ZMod 2) • T 5 := by
  intro T
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro s hs
    apply ite_eq_right
    omega
  · intro j hj
    interval_cases j <;> decide
  · intro h
    exact (by decide : triSum T 2 ≠ triSum T 8) (h 2 le_rfl)

end HigherToposTheory.WielandTower
