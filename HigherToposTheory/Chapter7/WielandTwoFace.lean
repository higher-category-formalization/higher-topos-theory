module

public import HigherToposTheory.Chapter7.WielandTwoFormula

/-!
# Triangle values on the faces of a six-simplex
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Omitting vertex `d` shifts the indices at or above it by one.
The formula also holds for triples on which `triVal` is zero by definition. -/
lemma triVal_face {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (β : ⦋6⦌ ⟶ m)
    (d : Fin 7) (i j k : ℕ) :
    triVal c (SimplexCategory.δ d ≫ β) i j k =
      triVal c β (i + if d.val ≤ i then 1 else 0) (j + if d.val ≤ j then 1 else 0)
        (k + if d.val ≤ k then 1 else 0) := by
  have shift (x : Fin 6) : (d.succAbove x).val = x.val + if d.val ≤ x.val then 1 else 0 := by
    split
    next h => rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    next h =>
      rw [Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_of_not_ge h), Fin.val_castSucc, Nat.add_zero]
  unfold triVal
  by_cases h : i < j ∧ j < k ∧ k ≤ 5
  · rw [dite_eq_left h, dite_eq_left (by split_ifs <;> omega), ← Category.assoc]
    congr 2
    ext (x : Fin 3)
    fin_cases x <;> exact shift _
  · rw [dite_eq_right h, dite_eq_right (by split_ifs <;> omega)]

end HigherToposTheory.WielandTower
