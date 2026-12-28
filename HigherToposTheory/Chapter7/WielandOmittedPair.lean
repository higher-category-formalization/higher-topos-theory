module

public import HigherToposTheory.Chapter7.WielandFaceProfile

/-!
# Omitted vertices of a codimension-two face

The two omitted vertices index the matrix entry read by `deletedRow` in the
face profile calculation for HTT Warning 7.2.2.31.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

/-- The inner coface skips `j` in the facet obtained by deleting `i`. -/
theorem omitted_pair {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (a : Fin (n + 3)) :
    (¬ ∃ b : Fin (n + 1), (SimplexCategory.δ j ≫ SimplexCategory.δ i).toOrderHom b = a) ↔
      a = i ∨ a = i.succAbove j := by
  change (¬ ∃ b, i.succAbove (j.succAbove b) = a) ↔ _
  by_cases h : a = i
  · subst a
    exact iff_of_true (fun ⟨b, hb⟩ => Fin.succAbove_ne i (j.succAbove b) hb) (Or.inl rfl)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
  simp only [Fin.succAbove_right_inj, Fin.exists_succAbove_eq_iff, not_ne_iff,
    Fin.succAbove_ne, false_or]

end HigherToposTheory.WielandTower
