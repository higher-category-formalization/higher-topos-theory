module

public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Basic

/-!
# Exchanging adjacent steps of a shuffle

The horizontal steps form a finset. Swapping two adjacent positions pairs
the shuffles whose steps at these positions have different directions.
-/

public section

namespace HigherToposTheory.WielandTower

variable {n : ℕ}

/-- Exchanging the same adjacent steps twice restores the shuffle. -/
theorem swap_twice (A : Finset (Fin (n+1))) (i : Fin n) :
    (A.map (Equiv.swap i.castSucc i.succ).toEmbedding).map
      (Equiv.swap i.castSucc i.succ).toEmbedding = A := by
  ext j
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]

/-- A shuffle fixed by the exchange takes both steps in the same direction. -/
theorem swap_fixed (A : Finset (Fin (n+1))) (i : Fin n)
    (h : A.map (Equiv.swap i.castSucc i.succ).toEmbedding = A) :
    i.castSucc ∈ A ↔ i.succ ∈ A := by
  simpa only [h, Equiv.symm_swap, Equiv.swap_apply_left] using
    (Finset.mem_map_equiv (s := A) (f := Equiv.swap i.castSucc i.succ) (b := i.castSucc))

end HigherToposTheory.WielandTower
