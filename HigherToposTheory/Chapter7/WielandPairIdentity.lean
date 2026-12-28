module

public import HigherToposTheory.Chapter7.WielandAlternate
public import HigherToposTheory.Chapter7.WielandParity

/-!
# Same-parity pairs and the integral connecting operation

For the first Steenrod square, the two parity classes of faces contribute
the carries in the positive and negative parts of the integral coboundary.
-/

public section

namespace HigherToposTheory.WielandTower

/-- When the alternating sum is even, the same-parity pair sum measures the
difference between halving the alternating sum and halving each term. -/
theorem sameParityPairs_int {N : ℕ} (v : Fin N → ℤ)
    (h : ((∑ i, ((-1 : ℤ) ^ i.val) • v i : ℤ) : ZMod 2) = 0) :
    sameParityPairs (fun i => (v i : ZMod 2)) =
      halfBit (∑ i, ((-1 : ℤ) ^ i.val) • v i) + ∑ i, halfBit (v i) := by
  rw [alt_eq_even_sub_odd] at h ⊢
  rw [← ZModModule.sub_eq_add, eq_sub_iff_add_eq, add_comm (sameParityPairs _),
    sameParityPairs_split, halfBit_sub _ _ h, halfBit_sum, halfBit_sum]
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N => i.val % 2 = 0) (fun i => halfBit (v i))
  simp only [Nat.mod_two_ne_zero] at split
  rw [← split, add_add_add_comm]

end HigherToposTheory.WielandTower
