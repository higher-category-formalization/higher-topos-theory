module

import all HigherToposTheory.Chapter7.WielandScalarBase

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane CategoryTheory.Limits

/-- Omitting an interior vertex repeats a parity. Collapse the adjacent pair
and include the resulting simplex as the last face. -/
private theorem factor (p : ℕ) (j : Fin (p+2)) (h0 : j ≠ 0) (hl : j ≠ Fin.last (p+1)) :
    ∃ f : ⦋p⦌ ⟶ ⦋p⦌, ¬ Mono f ∧ ∀ k : Fin (p+1),
      (((SimplexCategory.δ j).toOrderHom k).val : ZMod 2) = ((f.toOrderHom k).val : ZMod 2) := by
  simp only [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last] at h0 hl
  cases p with
  | zero => omega
  | succ p =>
    let i : Fin (p+1) := ⟨j.val - 1, by omega⟩
    refine ⟨SimplexCategory.σ i ≫ SimplexCategory.δ (Fin.last (p+1)), ?_, ?_⟩
    · intro h
      have := mono_of_mono (SimplexCategory.σ i) (SimplexCategory.δ (Fin.last (p+1)))
      exact Nat.not_succ_le_self p (SimplexCategory.len_le_of_mono (SimplexCategory.σ i))
    · intro k
      change ((j.succAbove k).val : ZMod 2) =
        (((Fin.last (p+1)).succAbove (i.predAbove k)).val : ZMod 2)
      rw [Fin.succAbove_last_apply, Fin.val_castSucc]
      have hi : i.castSucc.val = j.val - 1 := rfl
      have hkval : k.castSucc.val = k.val := rfl
      by_cases hk : k.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk,
          Fin.predAbove_of_le_castSucc _ _ (by omega), Fin.val_castSucc, Fin.coe_castPred]
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hk),
          Fin.predAbove_of_castSucc_lt _ _ (by omega), Fin.val_succ, Fin.val_pred,
          show k.val + 1 = k.val - 1 + 2 by omega, Nat.cast_add, ZMod.natCast_self, add_zero]

end HigherToposTheory.WielandTower.ShuffleWeight
