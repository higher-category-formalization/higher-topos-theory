module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Ordered sums of powers of two

For the polynomial extension argument associated to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
we count ordered ways to reach a common high degree using powers of two.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open Finset

/-- A decomposition of `2 ^ B` into at most `B` powers of two cannot use a one. -/
theorem power_sum_positive {B n : ℕ} (hn : n ≤ B) (v : Fin n → ℕ)
    (hv : ∑ i, 2 ^ v i = (2 : ℕ) ^ B) : ∀ i, 0 < v i := by
  intro i
  by_contra hi
  -- At each threshold, the terms below it sum to a positive multiple of it.
  -- Thus the total deficit from the threshold at least doubles and gains one threshold.
  have bound (k : ℕ) (hk : k ≤ B) : k * 2 ^ k ≤ ∑ j, (2 ^ k - 2 ^ v j : ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have split := sum_filter_add_sum_filter_not univ (fun j => v j < k + 1)
        (fun j => (2 : ℕ) ^ v j)
      rw [hv] at split
      have low : 2 ^ (k + 1) ≤ ∑ j with v j < k + 1, (2 : ℕ) ^ v j := by
        apply Nat.le_of_dvd (sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩, by positivity⟩)
        have high : 2 ^ (k + 1) ∣ ∑ j with ¬v j < k + 1, (2 : ℕ) ^ v j :=
          dvd_sum fun j hj => pow_dvd_pow 2 (le_of_not_gt (mem_filter.mp hj).2)
        apply (Nat.dvd_add_iff_left high).mpr
        rw [split]
        exact pow_dvd_pow 2 hk
      rw [Nat.succ_mul, pow_succ, ← mul_assoc]
      apply le_trans (add_le_add (Nat.mul_le_mul_right 2 (ih (by omega))) low)
      rw [sum_mul, sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      split
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show v j ≤ k by omega)
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ v j by omega)
        omega
  have strict : ∑ j, (2 ^ B - 2 ^ v j : ℕ) < ∑ _j : Fin n, (2 : ℕ) ^ B :=
    sum_lt_sum (fun _ _ => Nat.sub_le ..) ⟨i, mem_univ _, Nat.sub_lt (by positivity) (by positivity)⟩
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at strict
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ hn)) ((bound B le_rfl).trans_lt strict)

/-- Every exponent is bounded by the target exponent, so the ordered tuples form a finite type. -/
theorem power_sum_finite (B n : ℕ) :
    Finite {v : Fin n → ℕ // ∑ i, 2 ^ v i = (2 : ℕ) ^ B} := by
  apply Finite.of_injective (β := Fin n → Fin (B + 1)) (fun v i => ⟨v.val i, ?_⟩)
  · exact fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  · apply Nat.lt_succ_of_le
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    apply le_trans _ (le_of_eq v.property)
    exact single_le_sum (f := fun j => 2 ^ v.val j) (fun _ _ => Nat.zero_le _) (mem_univ i)

private abbrev Tuples (B n : ℕ) :=
  {v : Fin n → ℕ // ∑ i, 2 ^ v i = (2 : ℕ) ^ B}

private def flipPair {B n : ℕ} (v : Tuples B (n + 2)) : Tuples B (n + 2) :=
  ⟨Fin.cons (v.val (Fin.succ 0)) (Fin.cons (v.val 0) (fun i => v.val i.succ.succ)), by
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_left_comm] using v.property⟩

private theorem flipPair_twice {B n : ℕ} (v : Tuples B (n + 2)) :
    flipPair (flipPair v) = v := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl

private theorem diagonal {B n : ℕ} (v : Function.fixedPoints (@flipPair B n)) :
    v.val.val (Fin.succ 0) = v.val.val 0 :=
  congrArg (fun w : Tuples B (n + 2) => w.val 0) (Function.mem_fixedPoints_iff.mp v.property)

private def mergePair {B n : ℕ} (v : Function.fixedPoints (@flipPair B n)) :
    Tuples B (n + 1) :=
  ⟨Fin.cons (v.val.val 0 + 1) (fun i => v.val.val i.succ.succ), by
    have hv := v.val.property
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, diagonal v, ← add_assoc] at hv
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_succ, mul_two] using hv⟩

private def splitHead {B n : ℕ} (hn : n + 1 ≤ B) (v : Tuples B (n + 1)) :
    Function.fixedPoints (@flipPair B n) :=
  ⟨⟨Fin.cons (v.val 0 - 1) (Fin.cons (v.val 0 - 1) (fun i => v.val i.succ)), by
      have hp := power_sum_positive hn v.val v.property 0
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc, ← mul_two,
        ← pow_succ, Nat.sub_add_cancel hp]
      simpa only [Fin.sum_univ_succ] using v.property⟩, by
    apply Function.mem_fixedPoints_iff.mpr
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl⟩

-- Merge the equal pair by increasing its height. Positivity lets us reverse this
-- operation on every shorter tuple, including at the boundary of the length bound.
private def mergeEquiv {B n : ℕ} (hn : n + 1 ≤ B) :
    Function.fixedPoints (@flipPair B n) ≃ Tuples B (n + 1) where
  toFun := mergePair
  invFun := splitHead hn
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rfl
    · exact (diagonal v).symm
    · rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.sub_add_cancel (power_sum_positive hn v.val v.property 0)
    · rfl

/-- For positive length at most the target exponent, the number of ordered
decompositions into powers of two is odd. -/
theorem power_sum_odd {B n : ℕ} (h : 0 < n) (hn : n ≤ B) :
    Odd (Nat.card {v : Fin n → ℕ // ∑ i, 2 ^ v i = (2 : ℕ) ^ B}) := by
  classical
  change Odd (Nat.card (Tuples B n))
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have eq (v : Tuples B 1) : v.val 0 = B := by
        apply Nat.pow_right_injective (by decide : 2 ≤ 2)
        simpa using v.property
      have : Nonempty (Tuples B 1) := ⟨⟨fun _ => B, by simp⟩⟩
      have : Subsingleton (Tuples B 1) := ⟨fun v w => Subtype.ext (by
        funext i
        rw [Subsingleton.elim i 0, eq v, eq w])⟩
      rw [Nat.card_unique]
      exact odd_one
    | succ n =>
      have : Finite (Tuples B (n + 2)) := power_sum_finite B (n + 2)
      let _ := Fintype.ofFinite (Tuples B (n + 2))
      have hf : (@flipPair B n)^[2 ^ 1] = id := funext flipPair_twice
      have hc := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr (mergeEquiv (by omega : n + 1 ≤ B))] at hc
      exact Nat.odd_iff.mpr (Eq.trans hc (Nat.odd_iff.mp (ih (by omega) (by omega))))

end HigherToposTheory.WielandUnstableSquares
