module

public import HigherToposTheory.Chapter7.WielandFaceProfile
import Mathlib.Algebra.BigOperators.Fin

/-!
# Parity of deleted rows

For the face matrices of HTT Warning 7.2.2.31, deleting a zero diagonal entry
preserves the parity of each row. Symmetry is unnecessary for this step.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

variable {n : ℕ} (G : Fin (n+3) → Fin (n+3) → ZMod 2)

private theorem row_sum_eq (i : Fin (n+3)) :
    ∑ j, G i j = G i i + ∑ j, deletedRow G i j :=
  Fin.sum_univ_succAbove (G i) i

/-- With zero diagonal, the deleted and full rows are even simultaneously. -/
theorem deletedRow_sum_iff (hd : ∀ i, G i i = 0) (i : Fin (n+3)) :
    (∑ j, deletedRow G i j) = 0 ↔ (∑ j, G i j) = 0 := by
  rw [row_sum_eq G i, hd i, zero_add]

/-- The facet values of an even row with zero diagonal sum to zero. -/
theorem deletedRow_sum (hd : ∀ i, G i i = 0) (he : ∀ i, ∑ j, G i j = 0)
    (i : Fin (n+3)) : ∑ j, deletedRow G i j = 0 :=
  (deletedRow_sum_iff G hd i).2 (he i)

/-- If both rows are even, the omitted diagonal entry must vanish. -/
theorem diagonal_eq_zero_of_deletedRow_sum (he : ∀ i, ∑ j, G i j = 0)
    (i : Fin (n+3)) (h : ∑ j, deletedRow G i j = 0) : G i i = 0 := by
  have hi := he i
  rw [row_sum_eq G i, h, add_zero] at hi
  exact hi

end HigherToposTheory.WielandTower
