module

import HigherToposTheory.Chapter7.WielandFourFlat

/-!
# Four consecutive edges of a four-simplex

With all three cup indices zero, the two inner products read edges
01 and 12, then 23 and 34. Edge indicators detect the order of the inputs.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod SimplexCategory

private theorem fourEdges {m : SimplexCategory} (a b c d : Co 1 m) (β : ⦋4⦌ ⟶ m) :
    flat (p := 2) (q := 2) (r := 0) rfl 0 0 a b c d β =
      (a (mkOfSucc 0 ≫ β) * b (mkOfSucc 1 ≫ β)) *
      (c (mkOfSucc 2 ≫ β) * d (mkOfSucc 3 ≫ β)) := by
  rw [readFlat (p := 2) (q := 2) (n := 1) (s := 0) (t := 0) _ rfl rfl]
  simp only [cupKFun_zero_eq_awCup]
  congr 3 <;> ext i <;> fin_cases i <;> rfl

private def edgeIndicator (i : Fin 4) : Co 1 ⦋4⦌ :=
  fun α => if α.toOrderHom 0 = i.castSucc ∧ α.toOrderHom 1 = i.succ then 1 else 0

private theorem edgeIndicator_apply (i j : Fin 4) :
    edgeIndicator i (mkOfSucc j) = if j = i then 1 else 0 := by
  simp [edgeIndicator]

example : Function.Injective edgeIndicator := by
  intro i j h
  have he := congrFun h (mkOfSucc i)
  by_contra hij
  simp [edgeIndicator_apply, hij] at he

-- The product is one exactly when every edge is in its assigned slot.
example (σ : Fin 4 → Fin 4) :
    flat (p := 2) (q := 2) (N := 4) (r := 0) rfl 0 0
      (edgeIndicator (σ 0)) (edgeIndicator (σ 1))
      (edgeIndicator (σ 2)) (edgeIndicator (σ 3)) (𝟙 _) =
      if σ = id then 1 else 0 := by
  rw [fourEdges]
  have h : σ = id ↔ (0 = σ 0 ∧ 1 = σ 1) ∧ (2 = σ 2 ∧ 3 = σ 3) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩
      funext i
      fin_cases i
      exacts [h₀.symm, h₁.symm, h₂.symm, h₃.symm]
  simp only [Category.comp_id, edgeIndicator_apply, ite_mul, one_mul, zero_mul, ← ite_and, h]

end HigherToposTheory.WielandTower.FourFace
