module

public import HigherToposTheory.Chapter7.WielandGridPathData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

/-- If both coordinates recur away from the marked vertex, the path turns there. -/
theorem turn (a : Grid p q) (i : Fin (p + q + 1))
    (hl : ∃ j, j ≠ i ∧ a.L j = a.L i) (hr : ∃ j, j ≠ i ∧ a.R j = a.R i) :
    ∃ j k : Fin (p + q + 1), j.val + 1 = i.val ∧ i.val + 1 = k.val ∧
      (a.L j).val + 1 = (a.L k).val ∧ (a.R j).val + 1 = (a.R k).val := by
  obtain ⟨l, hli, el⟩ := hl
  obtain ⟨r, hri, er⟩ := hr
  have ti := a.total i
  -- Comparing the two repeats places the marked vertex strictly between them.
  have sides : l < i ∧ i < r ∨ r < i ∧ i < l := by
    have tl := a.total l
    have tr := a.total r
    rcases le_total l r with h | h
    · have := a.ml h
      have := a.mr h
      omega
    · have := a.ml h
      have := a.mr h
      omega
  let j : Fin (p + q + 1) := ⟨i.val - 1, by omega⟩
  let k : Fin (p + q + 1) := ⟨i.val + 1, by omega⟩
  have hj : j.val + 1 = i.val := by dsimp [j]; omega
  have hk : i.val + 1 = k.val := rfl
  refine ⟨j, k, hj, hk, ?_⟩
  have tj := a.total j
  have tk := a.total k
  rcases sides with h | h
  · have := a.ml.eq_of_ge_of_le el (i := j) (by omega) (by omega)
    have := a.mr.eq_of_ge_of_le er.symm (i := k) (by omega) (by omega)
    omega
  · have := a.mr.eq_of_ge_of_le er (i := j) (by omega) (by omega)
    have := a.ml.eq_of_ge_of_le el.symm (i := k) (by omega) (by omega)
    omega

end HigherToposTheory.WielandTower.GridPath
