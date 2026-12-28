module

public import HigherToposTheory.Chapter7.WielandProfileExt

/-!
# Adjacent pairs in a face profile

For the suspension test in HTT Warning 7.2.2.31, repeating a vertex gives
two consecutive copies of the same facet value in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {n : ℕ}

private lemma faceProfile_σ (t : (EM n) _⦋n⦌) (i : Fin (n+1)) (j : Fin (n+2)) :
    faceProfile ((EM n).map (SimplexCategory.σ i).op t) j =
      if j = i.castSucc ∨ j = i.succ then t.1.1 (𝟙 _) else 0 := by
  change t.1.1 (SimplexCategory.δ j ≫ SimplexCategory.σ i) = _
  split
  · next h =>
      rcases h with rfl | rfl
      · rw [SimplexCategory.δ_comp_σ_self]
      · rw [SimplexCategory.δ_comp_σ_succ]
  · next h =>
      -- Deleting any other vertex leaves both copies, so normalization applies.
      obtain ⟨ha, hb⟩ := not_or.mp h
      obtain ⟨a, ea⟩ := Fin.exists_succAbove_eq (Ne.symm ha)
      obtain ⟨b, eb⟩ := Fin.exists_succAbove_eq (Ne.symm hb)
      apply t.1.2
      rw [SimplexCategory.mono_iff_injective]
      intro hinj
      have hab : a = b := by
        apply hinj
        change i.predAbove (j.succAbove a) = i.predAbove (j.succAbove b)
        rw [ea, eb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      subst b
      exact Fin.castSucc_lt_succ.ne (ea.symm.trans eb)

/-- An operation vanishes on a profile supported equally on two consecutive facets. -/
theorem profileEval_adjacent (f : EM n ⟶ EM (n+1)) (i : Fin (n+1)) (a : ZMod 2) :
    profileEval f (fun j => if j = i.castSucc ∨ j = i.succ then a else 0) = 0 := by
  unfold profileEval
  split
  · next h =>
      let x := h.choose
      let t := (EM n).map (SimplexCategory.δ i.castSucc).op x
      have ht : t.1.1 (𝟙 _) = a := by
        change x.1.1 (𝟙 _ ≫ SimplexCategory.δ i.castSucc) = a
        rw [Category.id_comp]
        simpa [faceProfile, x] using congrFun h.choose_spec i.castSucc
      have hx : x = (EM n).map (SimplexCategory.σ i).op t := by
        apply faceProfile_ext
        rw [show faceProfile x = _ from h.choose_spec]
        funext j
        rw [faceProfile_σ, ht]
      change emEval f x = 0
      unfold emEval
      rw [hx, f.naturality_apply]
      change (f.app _ t).1.1 (𝟙 _ ≫ SimplexCategory.σ i) = 0
      rw [Category.id_comp]
      apply (f.app _ t).1.2
      intro hm
      exact Nat.not_succ_le_self n (SimplexCategory.len_le_of_mono (SimplexCategory.σ i))
  · rfl

/-- The zero profile is the adjacent pair with value zero. -/
theorem profileEval_zero (f : EM n ⟶ EM (n+1)) : profileEval f 0 = 0 := by
  change profileEval f (fun _ => 0) = 0
  simpa only [ite_self] using profileEval_adjacent f 0 0

end HigherToposTheory.WielandTower
