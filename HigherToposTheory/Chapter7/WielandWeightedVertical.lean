module

public import HigherToposTheory.Chapter7.WielandWeightedBase

/-!
# Cancellation between lower cups and the outer differential
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

variable {A : Target} (B : Nested A) (ρ : Exchange.S → (A ⟶ A))

private theorem swap (hb : Flip B ρ) (n p i : ℕ) :
    row B n p i i ≫ (ρ b).f n =
      slice (A := A) n p i fun s t _h _hi _hp x y =>
        coeff p i t s (by omega) y x • B n (n-p-i) s t (by omega) (i+1 : ZMod 2) x y := by
  unfold row slice
  unfold Flip at hb
  split
  · simp only [Preadditive.sum_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split
    · split
      · simp only [Preadditive.sum_comp, Linear.smul_comp, hb]
        rw [Finset.sum_comm]
      · omega
    · split
      · omega
      · simp
  · simp

private theorem twice (f : R ⟶ A.X n) : f + f = 0 := by
  rw [← two_smul (ZMod 2) f, show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem cancel (hb : Flip B ρ) (n p i : ℕ) :
    outer B n p i + lower B n p (i+1) =
      row B n p i i ≫ (ρ b).f n + row B n p i i := by
  rw [swap B ρ hb]
  simp only [outer, lower, row, slice, Nat.cast_add, Nat.cast_one]
  split
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split
    · simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [smul_add, add_smul, add_assoc, ← add_assoc _ _ (_ • _), twice, zero_add, add_comm]
    · rfl
  · rfl

theorem rows (n p : ℕ) :
    (∑ i ∈ Finset.range (n-p+1), row B n p i i) = prescribed B n p := by
  by_cases hp : p ≤ n <;> simp only [row, slice, prescribed, hp, ↓reduceDIte, Finset.sum_const_zero]

/-- At source height q = n+1-p, i=q has no outer differential and i=0
has no lower cups. The formula also covers q=0. -/
theorem vertical (hb : Flip B ρ) (n p : ℕ) :
    (∑ i ∈ Finset.range (n+1-p+1), outer B n p i) +
      (∑ i ∈ Finset.range (n+1-p+1), lower B n p i) =
      prescribed B n p ≫ (ρ b).f n + prescribed B n p := by
  by_cases hp : p ≤ n
  · have last : outer B n p (n-p+1) = 0 := by
      simp [outer, slice, hp]
    rw [show n+1-p = n-p+1 by omega, Finset.sum_range_succ, last, add_zero,
      Finset.sum_range_succ' (lower B n p), lower, add_zero, ← Finset.sum_add_distrib]
    simp_rw [cancel B ρ hb]
    rw [Finset.sum_add_distrib, ← Preadditive.sum_comp, rows]
  · rw [show n+1-p = 0 by omega]
    simp [outer, lower, slice, prescribed, hp]

theorem zeroHeight (n : ℕ) :
    outer B n (n+1) 0 + lower B n (n+1) 0 = 0 := by
  simp [outer, lower, slice]

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
