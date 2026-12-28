module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Codimension-one faces in the cup formula

Identifying the face that omits vertex `j` with the coface `δ j` lets the
cup formula and the simplicial coboundary use the same face maps.
-/

public section

open HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower

/-- The vertices other than `j`, in order, give the `j`th coface. -/
theorem faceOfFinset_univ_erase {n : ℕ} (j : Fin (n + 2))
    (h : (Finset.univ.erase j).card = n + 1) :
    faceOfFinset (Finset.univ.erase j) h = SimplexCategory.δ j := by
  have e : j.succAboveOrderEmb = (Finset.univ.erase j).orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique' h fun i =>
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  unfold faceOfFinset
  rw [← e]
  rfl

/-- Use an identification of the face set with the complement of a vertex. -/
theorem faceOfFinset_eq_delta {n : ℕ} {s : Finset (Fin (n + 2))} (h : s.card = n + 1)
    (j : Fin (n + 2)) (hs : s = Finset.univ.erase j) :
    faceOfFinset s h = SimplexCategory.δ j := by
  have hj : (Finset.univ.erase j).card = n + 1 := hs ▸ h
  exact (faceOfFinset_eq_of_eq h hj hs).trans (faceOfFinset_univ_erase j hj)

end HigherToposTheory.WielandTower
