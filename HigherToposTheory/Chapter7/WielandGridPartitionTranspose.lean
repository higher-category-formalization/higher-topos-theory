module

public import HigherToposTheory.Chapter7.WielandGridPartitionData

/-!
# Transposing marked shuffle paths

Exchanging the axes preserves the position of the marked vertex and exchanges
the two tests for a coordinate occurring only once.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPartition

open GridPath

variable {p q : ℕ}

/-- Exchange the two coordinates of a grid path. -/
@[expose] public def swap (a : Grid p q) : Grid q p where
  L i := a.R (Fin.cast (by omega) i)
  R i := a.L (Fin.cast (by omega) i)
  ml _ _ h := a.mr h
  mr _ _ h := a.ml h
  total i := (Nat.add_comm _ _).trans (a.total (Fin.cast (by omega) i))

/-- Transpose a path while retaining the position of its mark. -/
public def transpose (p q : ℕ) : Flag p q ≃ Flag q p :=
  Equiv.prodCongr ⟨swap, swap, fun _ => rfl, fun _ => rfl⟩ (finCongr (by omega))

/-- A unique left coordinate becomes a unique right coordinate under transposition. -/
public theorem trans_side (t : Flag p q) : LoneR (transpose p q t) ↔ LoneL t := by
  constructor <;> intro h j hj <;>
    exact h (Fin.cast (by omega) j) ((Fin.cast_injective (by omega)).ne hj)

end HigherToposTheory.WielandTower.GridPartition
