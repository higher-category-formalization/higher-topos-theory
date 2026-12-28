module

public import HigherToposTheory.Chapter7.WielandTwoFormula

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- On a six-simplex, the cocycle equation on the tetrahedron with vertices
`0, i, j, k` determines the opposite face from the three faces through zero. -/
theorem triVal_closed {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2) (hc : cobdry c = 0)
    (β : ⦋6⦌ ⟶ m) (i j k : ℕ) (hi : 0 < i) (hij : i < j) (hjk : j < k) (hk : k ≤ 6) :
    triVal c β i j k = triVal c β 0 j k + triVal c β 0 i k + triVal c β 0 i j := by
  let τ : ⦋3⦌ ⟶ ⦋6⦌ := SimplexCategory.mkHom
    (⟨![0, ⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> omega⟩ : Fin 4 →o Fin 7)
  have h := congrFun hc (τ ≫ β)
  rw [cobdry_zmod2_apply, Fin.sum_univ_four, Pi.zero_apply] at h
  apply add_right_cancel (b := triVal c β 0 j k + triVal c β 0 i k + triVal c β 0 i j)
  rw [zmod2_add_self, ← add_assoc, ← add_assoc, ← h]
  simp (disch := omega) only [triVal, dite_eq_left, ← Category.assoc]
  congr 5 <;> ext x <;> fin_cases x <;> rfl

end HigherToposTheory.WielandTower
