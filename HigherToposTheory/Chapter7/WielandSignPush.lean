module

public import HigherToposTheory.Chapter7.WielandCrossings
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Shuffle signs on cofaces

Deleting the skipped vertex from both faces recovers the original exclusive
vertices in their original order, so the shuffle sign is unchanged.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- An order embedding preserves the shuffle of the exclusive vertices. -/
theorem faceSign_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (E O : Finset α) :
    faceSign (E.map f.toEmbedding) (O.map f.toEmbedding) = faceSign E O := by
  rw [faceSign, faceSign, ← Finset.map_sdiff, ← Finset.map_sdiff, crossings_map]

/-- The sign on a coface after erasing the skipped vertex from both faces. -/
theorem faceSign_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2)) :
    faceSign ((evenFaceSet (I₀.map v.succAboveEmb)).erase v)
      ((oddFaceSet (I₀.map v.succAboveEmb)).erase v) =
      faceSign (evenFaceSet I₀) (oddFaceSet I₀) := by
  rw [← evenFaceSet_map_succAbove, ← oddFaceSet_map_succAbove]
  exact faceSign_map v.succAboveOrderEmb _ _

end HigherToposTheory.WielandTower
