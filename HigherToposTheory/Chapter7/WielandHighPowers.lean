module

public import HigherToposTheory.Chapter7.WielandTupleLeading
import HigherToposTheory.Chapter7.WielandBinaryBound

/-!
# Separating the two degrees in the polynomial tensor test

For the prime-two approach to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
choose the polynomial degree so that even after lowering its heights once,
they are strictly above all heights in the factor of degree `l`.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

private theorem above_offset {B a : ℕ} (ha : a ≤ B) (k : ℕ) (v : Fin a → ℕ)
    (hv : mass v = 2 ^ (B + k)) : ∀ i, k < v i := by
  induction k generalizing v with
  | zero => exact power_sum_positive ha v hv
  | succ k ih =>
    have hp := power_sum_positive (B := B + k.succ) (by omega) v hv
    have hl : mass (lower v) = 2 ^ (B + k) := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
      rw [← pow_succ, Nat.add_assoc, ← hv]
      unfold mass
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← pow_succ, lower, Nat.sub_add_cancel (hp i)]
    intro i
    have hi := ih (lower v) hl i
    unfold lower at hi
    omega

/-- Every high coordinate stays above the low cutoff after one lowering. -/
theorem high_powers {B l a : ℕ} (ha : a ≤ B) (v : Fin a → ℕ)
    (hv : mass v = 2 ^ (B + l + 1)) : ∀ i, l + 1 < v i :=
  above_offset ha (l + 1) v hv

/-- Every coordinate of a low tuple lies at or below the cutoff. -/
theorem low_powers {l a : ℕ} (v : Fin a → ℕ) (hv : mass v = l) : ∀ i, v i ≤ l :=
  fun i => (height_le_mass v i).trans_eq hv

/-- The ordered high tuples contribute an odd multiplicity to the test. -/
theorem high_powers_odd {B l a : ℕ} (h : 0 < a) (ha : a ≤ B) :
    Odd (Nat.card (Level a (2 ^ (B + l + 1)))) :=
  power_sum_odd (B := B + l + 1) h (by omega)

/-- A positive number of labels admits a high tuple in the test range. -/
theorem high_powers_nonempty {B l a : ℕ} (h : 0 < a) (ha : a ≤ B) :
    Nonempty (Level a (2 ^ (B + l + 1))) := by
  obtain ⟨m, hm⟩ := high_powers_odd (l := l) h ha
  exact (Nat.card_pos_iff.mp (hm.symm ▸ Nat.succ_pos (2 * m))).1

end HigherToposTheory.WielandUnstableSquares
