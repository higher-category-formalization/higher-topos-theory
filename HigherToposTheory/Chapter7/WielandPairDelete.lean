module

public import HigherToposTheory.Chapter7.WielandPairProfile

/-!
# Deleting a coordinate from a pair profile

In the matrix test for HTT Warning 7.2.2.31, deleting a diagonal zero shifts
each marked position above the diagonal down by one.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- Deleting a position distinct from both marked positions preserves a pair profile. -/
theorem deleted_pair {n : ℕ} (i : Fin (n+3)) {a b : ℕ} (ha : a ≠ i.val) (hb : b ≠ i.val) :
    (fun j : Fin (n+2) => pairProfile (N := n+3) a b (i.succAbove j)) =
      pairProfile (if a < i.val then a else a-1) (if b < i.val then b else b-1) := by
  funext j
  have shift (k : ℕ) (hk : k ≠ i.val) :
      (i.succAbove j).val = k ↔ j.val = (if k < i.val then k else k-1) := by
    simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
    split <;> split <;> omega
  simp only [pairProfile, shift a ha, shift b hb]

end HigherToposTheory.WielandTower
