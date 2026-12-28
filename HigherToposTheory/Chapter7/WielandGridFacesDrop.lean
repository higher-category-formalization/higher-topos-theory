module

public import HigherToposTheory.Chapter7.WielandGridFacesData

/-! # Deleting a shuffle vertex with a unique right coordinate -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- Delete the marked vertex and close the gap in the right coordinate. -/
theorem drop_exists (a : Grid p (q + 1)) (i : Fin (p + q + 2)) (h : Single a i) :
    ∃ b : Grid p q, Fits a i b (a.R i) := by
  choose R hR using fun j : Fin (p + q + 1) =>
    Fin.exists_succAbove_eq (h _ (Fin.succAbove_ne i j))
  have mono := (Fin.strictMono_succAbove i).monotone
  refine ⟨⟨a.L ∘ i.succAbove, R, a.ml.comp mono, ?_, ?_⟩, rfl, fun _ => rfl,
    fun j => (hR j).symm⟩
  · intro j k hjk
    apply (Fin.strictMono_succAbove (a.R i)).le_iff_le.mp
    rw [hR, hR]
    exact a.mr (mono hjk)
  · intro j
    change (a.L (i.succAbove j)).val + (R j).val = j.val
    have ht := a.total (i.succAbove j)
    rw [← hR] at ht
    -- The two gaps shift the index and right coordinate on the same side.
    have hn := h _ (Fin.succAbove_ne i j)
    rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with hj | hj
    · have hr := lt_of_le_of_ne (a.mr hj.le) hn
      rw [← hR] at hr
      rw [Fin.succAbove_of_castSucc_lt _ _ ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp hr)] at ht
      rw [Fin.succAbove_of_castSucc_lt _ _ ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp hj)] at ht ⊢
      exact ht
    · have hr := lt_of_le_of_ne (a.mr hj.le) hn.symm
      rw [← hR] at hr
      rw [Fin.succAbove_of_le_castSucc _ _ ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hr)] at ht
      rw [Fin.succAbove_of_le_castSucc _ _ ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hj)] at ht ⊢
      exact Nat.succ.inj ht

end HigherToposTheory.WielandTower.GridFaces
