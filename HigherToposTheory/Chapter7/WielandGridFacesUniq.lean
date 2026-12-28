module

public import HigherToposTheory.Chapter7.WielandGridFacesData

/-!
# Uniqueness of deletion and insertion for right boundary faces
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridFaces

open GridPath

variable {p q : ℕ}

/-- The marked path determines both the shorter path and the omitted right vertex. -/
theorem drop_unique {a : Grid p (q + 1)} {i} {b c : Grid p q} {k l}
    (h : Fits a i b k) (g : Fits a i c l) : b = c ∧ k = l := by
  have e : k = l := h.1.symm.trans g.1
  subst l
  refine ⟨Grid.ext (fun j => (h.2.1 j).symm.trans (g.2.1 j)) ?_, rfl⟩
  exact fun j => Fin.succAbove_right_injective ((h.2.2 j).symm.trans (g.2.2 j))

/-- At a fixed position the omitted right vertex determines the inserted vertex. -/
theorem insert_unique {a d : Grid p (q + 1)} {i} {b : Grid p q} {k}
    (h : Fits a i b k) (g : Fits d i b k) : a = d := by
  have right : a.R i = d.R i := h.1.trans g.1.symm
  have left : a.L i = d.L i := by
    apply Fin.ext
    apply Nat.add_right_cancel (m := (a.R i).val)
    rw [a.total, right, d.total]
  refine Grid.ext ?_ ?_
  · exact Fin.succAboveCases i left fun j => (h.2.1 j).trans (g.2.1 j).symm
  · exact Fin.succAboveCases i right fun j => (h.2.2 j).trans (g.2.2 j).symm

end HigherToposTheory.WielandTower.GridFaces
