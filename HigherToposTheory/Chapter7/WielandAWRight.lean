module

public import HigherToposTheory.Chapter7.WielandAWFaces

/-!
# Right cofaces in the Alexander–Whitney differential

Deleting a vertex after vertex `p` leaves the front face unchanged and deletes
a noninitial vertex of the back face. The two remaining boundary terms use
the same pair of faces, so their contributions cancel with opposite signs.
-/

public section

open CategoryTheory HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.WielandTower

lemma awRight_front (p q : ℕ) (j : Fin (q + 1)) :
    frontFace p q ≫ SimplexCategory.δ (awRightIndex p q j) = frontFace p (q + 1) := by
  ext (i : Fin (p + 1)) : 3
  exact Fin.succAbove_of_castSucc_lt (awRightIndex p q j) ⟨i.val, by omega⟩
    (by change i.val < p + 1 + j.val; omega)

lemma awRight_back (p q : ℕ) (j : Fin (q + 1)) :
    backFace p q ≫ SimplexCategory.δ (awRightIndex p q j) =
      SimplexCategory.δ j.succ ≫ backFace p (q + 1) := by
  ext (i : Fin (q + 1)) : 3
  apply Fin.ext
  change ((awRightIndex p q j).succAbove ⟨p + i.val, by omega⟩).val =
    p + (j.succ.succAbove i).val
  unfold awRightIndex Fin.succAbove
  split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

lemma awSeam_front (p q : ℕ) :
    SimplexCategory.δ (Fin.last (p + 1)) ≫ awFront p q = frontFace p (q + 1) := by
  ext (i : Fin (p + 1)) : 3
  apply Fin.ext
  change ((Fin.last (p + 1)).succAbove i).val = i.val
  rw [Fin.succAbove_last, Fin.val_castSucc]

lemma awSeam_back (p q : ℕ) :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ backFace p (q + 1) = awBack p q := by
  ext (i : Fin (q + 1)) : 3
  apply Fin.ext
  change p + ((0 : Fin (q + 2)).succAbove i).val = p + 1 + i.val
  rw [Fin.zero_succAbove, Fin.val_succ, Nat.add_right_comm p 1, Nat.add_assoc]

end HigherToposTheory.WielandTower
