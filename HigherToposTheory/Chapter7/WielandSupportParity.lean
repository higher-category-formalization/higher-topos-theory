module

public import HigherToposTheory.Chapter7.WielandPairProfile

/-!
# Support parity for binary face profiles

For the matching construction in HTT Warning 7.2.2.31, a row of sum zero
has an even number of positions to pair.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Each nonzero entry contributes one to the row sum modulo two. -/
theorem sum_eq_zero_iff_support_even {N : ℕ} (v : Fin N → ZMod 2) :
    ∑ i, v i = 0 ↔ Even (Finset.univ.filter fun i => v i ≠ 0).card := by
  have h : ∀ x : ZMod 2, x = if x ≠ 0 then 1 else 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.natCast_card_filter]
  exact (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => h (v i))).to_iff

/-- The support of a zero-sum row can be paired. -/
theorem support_even {N : ℕ} (v : Fin N → ZMod 2) (hv : ∑ i, v i = 0) :
    Even (Finset.univ.filter fun i => v i ≠ 0).card :=
  (sum_eq_zero_iff_support_even v).mp hv

end HigherToposTheory.WielandTower
