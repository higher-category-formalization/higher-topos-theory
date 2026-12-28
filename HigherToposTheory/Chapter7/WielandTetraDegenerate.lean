module

public import HigherToposTheory.Chapter7.WielandTetraExt

/-!
# Degenerate tetrahedra in the degree-two Eilenberg–MacLane space

For the suspension calculation in HTT Warning 7.2.2.31, repeating a vertex
of a triangle gives two adjacent copies of its value in deletion order.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

private lemma tetraBits_σ (t : (EM 2) _⦋2⦌) (i : Fin 3) (j : Fin 4) :
    tetraBits ((EM 2).map (SimplexCategory.σ i).op t) j =
      if j = i.castSucc ∨ j = i.succ then t.1.1 (𝟙 _) else 0 := by
  change t.1.1 (SimplexCategory.δ j ≫ SimplexCategory.σ i) = _
  split
  · next h =>
      rcases h with rfl | rfl
      · rw [SimplexCategory.δ_comp_σ_self]
      · rw [SimplexCategory.δ_comp_σ_succ]
  · next h =>
      -- Both copies of the repeated vertex survive deletion.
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

/-- Normalized evaluation vanishes on the zero pattern and the three adjacent pairs. -/
theorem tetra_degenerate (f : EM 2 ⟶ EM 3) (x : (EM 2) _⦋3⦌)
    (h : tetraBits x = ![0, 0, 0, 0] ∨ tetraBits x = ![1, 1, 0, 0] ∨
      tetraBits x = ![0, 1, 1, 0] ∨ tetraBits x = ![0, 0, 1, 1]) : emEval f x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ j : Fin 4, tetraBits x j =
      if j = i.castSucc ∨ j = i.succ then tetraBits x i.castSucc else 0 := by
    rcases h with h | h | h | h <;> rw [h]
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  let t := (EM 2).map (SimplexCategory.δ i.castSucc).op x
  have hx : x = (EM 2).map (SimplexCategory.σ i).op t := by
    apply tetra_ext
    funext j
    rw [tetraBits_σ, hi j]
    change _ = if _ then x.1.1 (𝟙 _ ≫ SimplexCategory.δ i.castSucc) else 0
    rw [Category.id_comp]
    rfl
  unfold emEval
  rw [hx, f.naturality_apply]
  change (f.app _ t).1.1 (𝟙 _ ≫ SimplexCategory.σ i) = 0
  rw [Category.id_comp]
  apply (f.app _ t).1.2
  intro hm
  exact absurd (SimplexCategory.len_le_of_mono (SimplexCategory.σ i)) (by decide)

end HigherToposTheory.WielandTower
