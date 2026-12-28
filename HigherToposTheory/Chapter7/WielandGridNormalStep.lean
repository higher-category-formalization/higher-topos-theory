module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Crossing a level along a grid coordinate

A coordinate may stay constant for several steps. The first vertex above a
given level and its predecessor locate the edge that crosses that level.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridNormal

/-- A monotone coordinate from zero to the last vertex that increases by at most
one per step traverses every consecutive pair of values. -/
theorem crossing {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (hf : Monotone f)
    (hz : (f 0).val = 0) (he : (f (Fin.last n)).val = m)
    (hl : ∀ i j, i ≤ j → (f j).val ≤ (f i).val + (j.val - i.val))
    (k : Fin (m + 1)) (hk : k.val < m) :
    ∃ i j : Fin (n + 1), i.val + 1 = j.val ∧ f i = k ∧ (f j).val = k.val + 1 := by
  have hlast : k < f (Fin.last n) := by omega
  obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min {j | k < f j} ⟨Fin.last n, hlast⟩
  change k < f j at hj
  have hj₀ : 0 < j := lt_of_not_ge fun h => by
    have := hf h
    omega
  let i : Fin (n + 1) := ⟨j.val - 1, by omega⟩
  have hij : i.val + 1 = j.val := by simp only [i]; omega
  have hi : f i ≤ k := le_of_not_gt fun h => hmin i h (by omega)
  have hstep := hl i j (by omega)
  exact ⟨i, j, hij, by omega, by omega⟩

end HigherToposTheory.WielandTower.GridNormal
