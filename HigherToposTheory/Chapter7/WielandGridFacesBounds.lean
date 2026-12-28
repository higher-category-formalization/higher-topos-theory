module

public import HigherToposTheory.Chapter7.WielandGridFacesData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- At a cut for the right face missing `k`, the new left coordinate `i - k`
lies in the grid and fits monotonically between the two parts of the path. -/
theorem cut_bounds {b : Grid p q} {k : Fin (q + 2)} {i : Fin (p + q + 2)} (h : Cut b k i) :
    k.val ≤ i.val ∧ i.val ≤ k.val + p ∧
      ∀ j : Fin (p + q + 1), (j.val < i.val → (b.L j).val ≤ i.val - k.val) ∧
        (i.val ≤ j.val → i.val - k.val ≤ (b.L j).val) := by
  have left : k.val ≤ i.val ∧
      ∀ j : Fin (p + q + 1), j.val < i.val → (b.L j).val ≤ i.val - k.val := by
    by_cases hi : i.val < p + q + 1
    · let r : Fin (p + q + 1) := ⟨i.val, hi⟩
      have hr : k.val ≤ (b.R r).val := le_of_not_gt (mt (h r).mpr (lt_irrefl _))
      have ht : (b.L r).val + (b.R r).val = i.val := b.total r
      refine ⟨by omega, fun j hj => ?_⟩
      have := b.ml (show j ≤ r from hj.le)
      omega
    · exact ⟨by omega, fun j _ => by omega⟩
  have right : i.val ≤ k.val + p ∧
      ∀ j : Fin (p + q + 1), i.val ≤ j.val → i.val - k.val ≤ (b.L j).val := by
    by_cases hi : 0 < i.val
    · let l : Fin (p + q + 1) := ⟨i.val - 1, by omega⟩
      have hl : l.val = i.val - 1 := rfl
      have hr := (h l).mp (by omega)
      have ht := b.total l
      refine ⟨by omega, fun j hj => ?_⟩
      have := b.ml (show l ≤ j by omega)
      omega
    · exact ⟨by omega, fun j _ => by omega⟩
  exact ⟨left.1, right.1, fun j => ⟨left.2 j, right.2 j⟩⟩

end HigherToposTheory.WielandTower.GridFaces
