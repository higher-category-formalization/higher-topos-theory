module

public import HigherToposTheory.Chapter7.WielandGridFacesData
public import HigherToposTheory.Chapter7.WielandGridFacesBounds
public import HigherToposTheory.Chapter7.WielandGridFacesMono

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- Insert the missing right coordinate at the cut, keeping the left coordinates
of all the old vertices. -/
theorem insert_exists (b : Grid p q) (k : Fin (q + 2)) (i : Fin (p + q + 2))
    (h : Cut b k i) : ∃ a : Grid p (q + 1), Fits a i b k := by
  obtain ⟨hki, hip, bounds⟩ := cut_bounds h
  let x : Fin (p + 1) := ⟨i.val - k.val, by omega⟩
  refine ⟨⟨i.insertNth x b.L, i.insertNth k (k.succAbove ∘ b.R),
    insert_mono i x b.L b.ml bounds, ?_, ?_⟩, ?_⟩
  · apply insert_mono _ _ _ ((Fin.strictMono_succAbove k).monotone.comp b.mr)
    intro j
    constructor
    · exact fun hj => ((Fin.succAbove_lt_iff_castSucc_lt k (b.R j)).2 ((h j).mp hj)).le
    · exact fun hj => ((Fin.lt_succAbove_iff_le_castSucc k (b.R j)).2
        (le_of_not_gt (mt (h j).mpr (not_lt_of_ge hj)))).le
  · refine Fin.succAboveCases i ?_ ?_
    · simp only [Fin.insertNth_apply_same, x, Nat.sub_add_cancel hki]
    · intro j
      simp only [Fin.insertNth_apply_succAbove, Function.comp_apply]
      by_cases hj : j.val < i.val
      · rw [Fin.succAbove_of_castSucc_lt i j hj,
          Fin.succAbove_of_castSucc_lt k _ ((h j).mp hj)]
        exact b.total j
      · rw [Fin.succAbove_of_le_castSucc i j (le_of_not_gt hj),
          Fin.succAbove_of_le_castSucc k _ (le_of_not_gt (mt (h j).mpr hj))]
        exact congrArg Nat.succ (b.total j)
  · simp [Fits]

end HigherToposTheory.WielandTower.GridFaces
