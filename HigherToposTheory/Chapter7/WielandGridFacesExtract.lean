module

public import HigherToposTheory.Chapter7.WielandGridFacesData

/-!
# Recovering the marked vertex of a shuffle face
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ} {a : Grid p (q + 1)} {i : Fin (p + q + 2)} {b : Grid p q} {k : Fin (q + 2)}

/-- The right coordinate of the marked vertex occurs nowhere else on the path. -/
theorem fits_single (h : Fits a i b k) : Single a i := by
  intro j hj
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [h.2.2, h.1]
  exact k.succAbove_ne _

/-- The deletion position separates the right coordinates below the omitted value
from those at or above it. -/
theorem fits_cut (h : Fits a i b k) : Cut b k i := by
  intro j
  change j.castSucc < i ↔ (b.R j).castSucc < k
  rw [← Fin.succAbove_lt_iff_castSucc_lt, ← Fin.succAbove_lt_iff_castSucc_lt,
    ← h.2.2 j, ← h.1]
  exact ⟨fun hj => lt_of_le_of_ne (a.mr hj.le) (fits_single h _ hj.ne), a.mr.reflect_lt⟩

end HigherToposTheory.WielandTower.GridFaces
