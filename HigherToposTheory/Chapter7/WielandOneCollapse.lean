module

public import HigherToposTheory.Chapter7.WielandOneTriangle

/-!
# Collapsing a zero edge in the degree-one cocycle model

A simplex with a zero consecutive edge is fixed by the endomorphism that
moves the upper endpoint of that edge onto the lower one.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A zero consecutive edge gives a noninjective endomorphism fixing the simplex. -/
theorem one_collapse {k : ℕ} (x : (EM 1) _⦋k⦌) (i : Fin k)
    (h : x.1.1 (SimplexCategory.mkOfSucc i) = 0) :
    ∃ θ : ⦋k⦌ ⟶ ⦋k⦌, ¬ Function.Injective θ.toOrderHom ∧ (EM 1).map θ.op x = x := by
  let p : Fin (k + 1) →o Fin (k + 1) :=
    { toFun := fun a ↦ if a = i.succ then i.castSucc else a
      monotone' := by
        intro a b hab
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact i.castSucc_le_succ.trans (ha ▸ hab)
        · subst b
          exact Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hab ha)
        · exact hab }
  have moved : p i.succ = i.castSucc := ite_eq_left rfl
  have fixed (a) (ha : a ≠ i.succ) : p a = a := ite_eq_right ha
  have hp (a) : p a ≤ a := by
    change (if a = i.succ then i.castSucc else a) ≤ a
    split
    · subst a
      exact i.castSucc_le_succ
    · exact le_rfl
  have hz (a) : x.1.1 (SimplexCategory.mkOfLe (p a) a (hp a)) = 0 := by
    by_cases ha : a = i.succ
    · subst a
      rw [SimplexCategory.Hom.ext_one_left
        (SimplexCategory.mkOfLe (p i.succ) i.succ (hp i.succ)) (SimplexCategory.mkOfSucc i)
        moved rfl]
      exact h
    · rw [SimplexCategory.Hom.ext_one_left
        (SimplexCategory.mkOfLe (p a) a (hp a)) (SimplexCategory.mkOfLe a a le_rfl)
        (fixed a ha) rfl]
      exact one_loop x a
  refine ⟨SimplexCategory.mkHom p, ?_, ?_⟩
  · intro hinj
    have ne := i.castSucc_lt_succ.ne
    exact ne (hinj ((fixed _ ne).trans moved.symm))
  apply Subtype.ext
  apply Subtype.ext
  funext α
  change x.1.1 (α ≫ SimplexCategory.mkHom p) = x.1.1 α
  let a := α.toOrderHom 0
  let b := α.toOrderHom 1
  have hab : a ≤ b := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  -- Compare the two paths from p a to b, through p b and through a.
  have left := one_triangle x (p a) (p b) b (p.monotone hab) (hp b)
  have right := one_triangle x (p a) a b (hp a) hab
  rw [hz, add_zero] at left
  rw [hz, zero_add] at right
  rw [SimplexCategory.Hom.ext_one_left (α ≫ SimplexCategory.mkHom p)
    (SimplexCategory.mkOfLe (p a) (p b) (p.monotone hab)),
    SimplexCategory.Hom.ext_one_left α (SimplexCategory.mkOfLe a b hab)]
  exact left.symm.trans right

end HigherToposTheory.WielandTower
