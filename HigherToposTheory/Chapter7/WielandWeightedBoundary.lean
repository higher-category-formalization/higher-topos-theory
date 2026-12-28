module

public import HigherToposTheory.Chapter7.WielandWeightedFaces
public import HigherToposTheory.Chapter7.WielandWeightedHorizontal
public import HigherToposTheory.Chapter7.WielandWeightedVertical
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The two boundary terms of the weighted shuffle
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
open SimplicialSteenrod
noncomputable section

variable {A : Target} (B : Nested A) (ρ : Exchange.S → (A ⟶ A))

theorem endpoint (ha : Diagonal B ρ) (n p i : ℕ) (hp : p ≤ n) (hi : i ≤ n-p) :
    row B n p i i ≫ (ρ a).f n + row B n p i i =
      boxSum (p+1) (W p i) (ends (grid B n (n-p-i) i)) := by
  unfold Diagonal at ha
  unfold row slice boxSum
  simp only [dite_eq_left hp, Preadditive.sum_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases h : s+t = p+i
  · rw [dite_eq_left (And.intro h hi)]
    simp only [pair, W, dite_eq_left h, ends, grid, dite_eq_left (show n-p-i+(s+t)=n by omega),
      Preadditive.sum_comp, Linear.smul_comp, ha, smul_add, Finset.sum_add_distrib]
    exact add_comm _ _
  · simp [h, W, pair]

theorem crossed (n p i : ℕ) (hp : p ≤ n) (hi : i ≤ n-p) :
    boxSum (p+2) (cross p i) (grid B n (n-p-i) i) = lower B n (p+1) i := by
  cases i with
  | zero => simp [boxSum, cross, pair, lower]
  | succ i =>
    simp only [lower, slice, boxSum]
    rw [dite_eq_left (show p+1 ≤ n by omega)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : s+t = p+1+i
    · simp only [pair, cross, Pi.add_apply, swap, W, dite_eq_left h,
        dite_eq_left (show t+s=p+1+i by omega), dite_eq_left (And.intro h (show i ≤ n-(p+1) by omega)),
        grid, dite_eq_left (show n-(p+1)-i+(s+t)=n by omega), show n-p-(i+1)=n-(p+1)-i by omega]
    · simp [h, show t+s ≠ p+1+i by omega, pair, cross, W, swap]

theorem innerSucc (ha : Diagonal B ρ) (n p i : ℕ) (hp : p ≤ n) (hi : i ≤ n-p) :
    inner B n (p+1) i =
      (row B n p i i ≫ (ρ a).f n + row B n p i i) + lower B n (p+1) i := by
  rw [endpoint B ρ ha n p i hp hi, horizontal,
    crossed B n p i hp hi, add_assoc _ (lower _ _ _ _)]
  rw [← two_smul F, show (2:F) = 0 by decide, zero_smul, add_zero]
  unfold inner
  rw [show n+1-(p+1)=n-p by omega]

theorem innerZero (n i : ℕ) : inner B n 0 i = lower B n 0 i := by
  cases i <;> simp [inner, lower, slice, boxSum, pair, left, right]
  intro h _
  subst h
  have pt (x y : F) : coeff 0 0 0 0 rfl x y + coeff 0 0 0 0 rfl y x = 0 := by
    simp only [coeff, cupKFun_zero_eq_awCup]
    fin_cases x <;> fin_cases y <;> decide
  simp only [pt, zero_smul, Finset.sum_const_zero]

theorem sumInner (ha : Diagonal B ρ) (n p : ℕ) (hp : p ≤ n+1) :
    (∑ i ∈ Finset.range (n+1-p+1), inner B n p i) =
      (if p=0 then 0 else prescribed B n (p-1) ≫ (ρ a).f n + prescribed B n (p-1)) +
      ∑ i ∈ Finset.range (n+1-p+1), lower B n p i := by
  cases p with
  | zero => simp [innerZero]
  | succ p =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [← rows, Preadditive.sum_comp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => innerSucc B ρ ha n p i (by omega) ?_
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem boundary (hf : Faces B) (ha : Diagonal B ρ) (hb : Flip B ρ)
    (n p : ℕ) (hp : p ≤ n+1) :
    prescribed B (n+1) p ≫ A.d (n+1) n =
      (if p = 0 then 0 else prescribed B n (p-1) ≫ (ρ a).f n + prescribed B n (p-1)) +
      (prescribed B n p ≫ (ρ b).f n + prescribed B n p) := by
  rw [← rows B (n+1), Preadditive.sum_comp, ← vertical B ρ hb]
  have h := sumInner B ρ ha n p hp
  rw [add_left_comm, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => rowDiff B hf n p i hp ?_
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
