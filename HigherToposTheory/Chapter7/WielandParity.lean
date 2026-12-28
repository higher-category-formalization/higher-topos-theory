module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pairs of faces of equal parity

The comparison of the first simplicial square with the integral connecting
operation groups the face values by the sign in the alternating sum.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Sum the products over pairs of distinct indices of equal parity, each counted once. -/
def sameParityPairs {N : ℕ} (v : Fin N → ZMod 2) : ZMod 2 :=
  ∑ j, ∑ k with j < k, if j.val % 2 = k.val % 2 then v j * v k else 0

/-- The two faces of an edge have opposite signs. -/
theorem sameParityPairs_two (v : Fin 2 → ZMod 2) : sameParityPairs v = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k hk
  have h := (Finset.mem_filter.mp hk).2
  exact ite_eq_right (by omega)

end HigherToposTheory.WielandTower
