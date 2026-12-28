module

public import HigherToposTheory.Chapter7.WielandAWFaces

/-!
# Left terms of the Alexander–Whitney differential

Deleting a vertex numbered at most `p` deletes the corresponding vertex
of the front face and shifts every vertex of the back face by one.
-/

public section

open CategoryTheory HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.WielandTower

lemma awLeft_front (p q : ℕ) (i : Fin (p + 1)) :
    frontFace p q ≫ SimplexCategory.δ (awLeftIndex p q i) =
      SimplexCategory.δ i.castSucc ≫ awFront p q := by
  ext (x : Fin (p + 1))
  change ((awLeftIndex p q i).succAbove ⟨x.val, by omega⟩).val = (i.castSucc.succAbove x).val
  rcases lt_or_ge x i with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [Fin.succAbove_castSucc_of_le _ _ h, Fin.succAbove_of_le_castSucc _ _ h]
    rfl

lemma awLeft_back (p q : ℕ) (i : Fin (p + 1)) :
    backFace p q ≫ SimplexCategory.δ (awLeftIndex p q i) = awBack p q := by
  ext (x : Fin (q + 1))
  change ((awLeftIndex p q i).succAbove ⟨p + x.val, by omega⟩).val = p + 1 + x.val
  rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ p + x.val; omega), Fin.val_succ]
  exact Nat.add_right_comm p x.val 1

end HigherToposTheory.WielandTower
