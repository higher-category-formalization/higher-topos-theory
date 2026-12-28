module

import all HigherToposTheory.Chapter7.WielandScalarBase

/-!
# Cancellation at a repeated bit of an alternating cochain
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

private lemma repeat_support {s : ℕ} {v : Fin (s+2) → ZMod 2} {x : ZMod 2}
    {j : Fin (s+1)} (h : v j.castSucc = v j.succ) (i : Fin (s+2))
    (ha : ∀ k : Fin (s+1), v (i.succAbove k) = x + (k.val : ZMod 2)) :
    i = j.castSucc ∨ i = j.succ := by
  by_contra hi
  -- Both copies survive as consecutive entries if we omit any other vertex.
  obtain ⟨a, b, hab, ha', hb'⟩ : ∃ a b : Fin (s+1), b.val = a.val + 1 ∧
      i.succAbove a = j.castSucc ∧ i.succAbove b = j.succ := by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hi
    by_cases hij : i.val < j.val
    · refine ⟨⟨j.val - 1, by omega⟩, j, by dsimp; omega, ?_, ?_⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val ≤ j.val - 1; omega)]
        exact Fin.ext (show j.val - 1 + 1 = j.val by omega)
      · exact Fin.succAbove_of_le_castSucc _ _ hij.le
    · refine ⟨j, ⟨j.val + 1, by omega⟩, rfl, ?_, ?_⟩
      · exact Fin.succAbove_of_castSucc_lt _ _ (show j.val < i.val by omega)
      · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.val + 1 < i.val by omega)]
        rfl
  rw [← ha', ← hb', ha, ha, hab, Nat.cast_add, Nat.cast_one, ← add_assoc] at h
  exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))

private lemma repeat_delete {s : ℕ} {v : Fin (s+2) → ZMod 2} {j : Fin (s+1)}
    (h : v j.castSucc = v j.succ) :
    (fun k => v (j.castSucc.succAbove k)) = fun k => v (j.succ.succAbove k) := by
  funext k
  rcases lt_trichotomy k j with hk | rfl | hk
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hk),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hk.le)]
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hk.le),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hk)]

/-- The two possible deletions give the same summand and cancel modulo two. -/
private lemma repeat_zero (s : ℕ) (v : Fin (s+2) → ZMod 2) (x : ZMod 2) (j : Fin (s+1))
    (h : v j.castSucc = v j.succ) :
    (∑ i : Fin (s+2), if ∀ k : Fin (s+1), v (i.succAbove k) = x + (k.val : ZMod 2)
      then (1 : ZMod 2) else 0) = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ}),
    Finset.sum_pair Fin.castSucc_lt_succ.ne]
  · simp only [show ∀ k, v (j.castSucc.succAbove k) = v (j.succ.succAbove k) from
      fun k => congrFun (repeat_delete h) k, zmod2_add_self]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact ite_eq_right fun ha => hi (repeat_support h i ha)

end HigherToposTheory.WielandTower.ShuffleWeight
