module

public import HigherToposTheory.Chapter7.WielandSignedCup

/-!
# Crossings in signed overlap products

Inserting an exclusive vertex adds the inversions involving that vertex.
Relabelling both blocks by an order embedding preserves all inversions.
-/

public section

namespace HigherToposTheory.WielandTower

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {X Y : Finset α} {v : α}

/-- A new first-block vertex crosses the earlier vertices of the second block. -/
theorem crossings_insert_left (h : v ∉ X) :
    crossings (insert v X) Y = crossings X Y + (Y.filter (· < v)).card := by
  rw [crossings, Finset.sum_insert h, Nat.add_comm, crossings]

/-- A new second-block vertex crosses the later vertices of the first block. -/
theorem crossings_insert_right (h : v ∉ Y) :
    crossings X (insert v Y) = crossings X Y + (X.filter (v < ·)).card := by
  simp only [crossings, Finset.card_filter, Finset.sum_insert h, Finset.sum_add_distrib]
  exact Nat.add_comm _ _

/-- An order embedding preserves the crossing count of two blocks. -/
theorem crossings_map (f : α ↪o β) (X Y : Finset α) :
    crossings (X.map f.toEmbedding) (Y.map f.toEmbedding) = crossings X Y := by
  simp [crossings, Finset.sum_map, Finset.filter_map]

end HigherToposTheory.WielandTower
