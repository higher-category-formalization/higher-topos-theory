module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridNormal

/-- A nonmonic simplex map identifies two consecutive vertices. -/
theorem repeat_adjacent {p : ℕ} {k : SimplexCategory} (α : ⦋p⦌ ⟶ k) (h : ¬ Mono α) :
    ∃ i j : Fin (p + 1), i.val + 1 = j.val ∧ α.toOrderHom i = α.toOrderHom j := by
  rw [SimplexCategory.mono_iff_injective, Fin.orderHom_injective_iff] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i.castSucc, i.succ, rfl, hi⟩

end HigherToposTheory.WielandTower.GridNormal
