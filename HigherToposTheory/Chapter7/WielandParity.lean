module

public import HigherToposTheory.Chapter7.WielandPairs
import all HigherToposTheory.Chapter7.WielandPairs

/-!
# Pairs of faces of equal parity

The comparison of the first simplicial square with the integral connecting
operation groups the face values by the sign in the alternating sum.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Sum the products over pairs of distinct indices of equal parity, each counted once. -/
@[expose] def sameParityPairs {N : ℕ} (v : Fin N → ZMod 2) : ZMod 2 :=
  ∑ j, ∑ k with j < k, if j.val % 2 = k.val % 2 then v j * v k else 0

/-- Group the pairs by the common parity of their indices. -/
theorem sameParityPairs_split {N : ℕ} (v : Fin N → ZMod 2) :
    sameParityPairs v =
      pairSum (Finset.univ.filter fun j => j.val % 2 = 0) v +
      pairSum (Finset.univ.filter fun j => j.val % 2 = 1) v := by
  simp only [sameParityPairs, pairSum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
    simp [hj] <;>
    apply Finset.sum_congr rfl <;>
    intro k _ <;>
    split_ifs <;> first | rfl | omega

/-- The two faces of an edge have opposite signs. -/
theorem sameParityPairs_two (v : Fin 2 → ZMod 2) : sameParityPairs v = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k hk
  have h := (Finset.mem_filter.mp hk).2
  exact ite_eq_right (by omega)

end HigherToposTheory.WielandTower
