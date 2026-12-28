module

public import HigherToposTheory.Chapter7.WielandTupleSquares
import HigherToposTheory.Chapter7.WielandHighPowers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separating the two degrees in a tuple of powers of two

For the tensor extension problem in the Wieland example of
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
split the labels of a tuple of degree `2 ^ (B + l + 1) + l` at height `l`.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Labels of the entries whose heights are at most `l`. -/
def lowSet {d : ℕ} (l : ℕ) (v : Fin d → ℕ) :=
  Finset.univ.filter (fun i => v i ≤ l)

open Finset

/-- The labels above the cutoff account for the entire power of two. -/
theorem highSet_mass {B l d : ℕ} (hd : d ≤ B) (v : Fin d → ℕ)
    (hv : mass v = 2 ^ (B + l + 1) + l) :
    ∑ i ∈ (lowSet l v)ᶜ, 2 ^ v i = 2 ^ (B + l + 1) := by
  let s := lowSet l v
  let H := ∑ i ∈ sᶜ, 2 ^ v i
  let D := 2 ^ (B + l + 1)
  let q := 2 ^ (l + 1)
  have total : (∑ i ∈ s, 2 ^ v i) + H = D + l :=
    (sum_add_sum_compl s _).trans hv
  have hD : q ∣ D := pow_dvd_pow 2 (by omega)
  have hH : q ∣ H := dvd_sum fun i hi => by
    have hi' : l < v i := by simpa [s, lowSet] using hi
    exact pow_dvd_pow 2 hi'
  have hq : l < q := lt_trans (Nat.lt_succ_self l) Nat.lt_two_pow_self
  change H = D
  have hle : H ≤ D := by
    by_contra! h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hH hD)
    omega
  -- Replace the low entries by one height-(l+1) entry for each missing block.
  obtain ⟨p, hp⟩ := Nat.dvd_sub hD hH
  rw [Nat.mul_comm] at hp
  have hcard : p ≤ s.card := by
    have bound := sum_le_card_nsmul s (fun i => 2 ^ v i) q fun i hi =>
      Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le (mem_filter.mp hi).2)
    rw [smul_eq_mul] at bound
    exact Nat.le_of_mul_le_mul_right (c := q) (by omega) (by omega)
  let t := sᶜ
  let e := Fintype.equivFin (↥t ⊕ Fin p)
  let w := Sum.elim (fun i : ↥t => v i) (fun _ : Fin p => l + 1)
  have size : Fintype.card (↥t ⊕ Fin p) ≤ B := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    unfold t
    have := card_add_card_compl s
    rw [Fintype.card_fin] at this
    omega
  have hm : mass (w ∘ e.symm) = D := by
    simp only [mass, Function.comp_apply]
    rw [Equiv.sum_comp e.symm (fun x => 2 ^ w x), Fintype.sum_sum_type]
    change (∑ i : ↥t, 2 ^ v i) + (∑ _ : Fin p, q) = D
    rw [← sum_subtype t (fun _ => Iff.rfl) (fun i => 2 ^ v i), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
    change H + p * q = D
    omega
  by_cases h : p = 0
  · rw [h, zero_mul] at hp
    omega
  have bad := high_powers (l := l) size _ hm (e (.inr ⟨0, by omega⟩))
  simp [w] at bad

/-- The labels at or below the cutoff have total degree exactly `l`. -/
theorem lowSet_mass {B l d : ℕ} (hd : d ≤ B) (v : Fin d → ℕ)
    (hv : mass v = 2 ^ (B + l + 1) + l) :
    ∑ i ∈ lowSet l v, 2 ^ v i = l := by
  have total := (sum_add_sum_compl (lowSet l v) (fun i => 2 ^ v i)).trans hv
  rw [highSet_mass hd v hv, Nat.add_comm] at total
  exact Nat.add_left_cancel total

end HigherToposTheory.WielandUnstableSquares
