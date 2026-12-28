module

public import HigherToposTheory.Chapter7.WielandWalkBase

public section

namespace HigherToposTheory.WielandTower.Walk

/-- Exchanging adjacent steps preserves the face omitting the vertex between them. -/
theorem swap_path {n : ℕ} (A : Finset (Fin (n+1))) (v : V) (i : Fin n) :
    path (A.map (Equiv.swap i.castSucc i.succ).toEmbedding) v ∘ i.succ.castSucc.succAbove =
      path A v ∘ i.succ.castSucc.succAbove := by
  funext j
  simp only [Function.comp_apply, path]
  congr 1
  symm
  apply Finset.sum_equiv (Equiv.swap i.castSucc i.succ)
  · intro k
    -- A surviving prefix contains both exchanged positions or neither.
    have h := Fin.val_ne_of_ne (Fin.succAbove_ne i.succ.castSucc j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | subst k
    all_goals
      simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
      omega
  · intro k _
    have h := Finset.mem_map' (s := A) (a := k) (Equiv.swap i.castSucc i.succ).toEmbedding
    simp only [Equiv.toEmbedding_apply] at h
    simp only [step, h]

end HigherToposTheory.WielandTower.Walk

namespace HigherToposTheory.WielandTower

export Walk (swap_path)

end HigherToposTheory.WielandTower
