module

public import HigherToposTheory.Chapter7.WielandWeightedShift
public import HigherToposTheory.Chapter7.WielandScalarZero
public import HigherToposTheory.Chapter7.WielandScalarSucc
import all HigherToposTheory.Chapter7.WielandScalarNorm

/-!
# The two simultaneous endpoints and the crossed lower cups
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

variable {M : Type} [AddCommGroup M] [Module F M]

def cross (p : ℕ) : ℕ → Grid F
  | 0 => 0
  | i+1 => W (p+1) i + swap (W (p+1) i)

theorem recGrid (p i : ℕ) :
    dxy (W p i) = dx (W (p+1) i) + dy (W (p+1) i) + cross p i := by
  funext s t x y
  cases i with
  | zero =>
    by_cases h : s+t = p+0
    · simpa only [dxy, dx, dy, W, Pi.add_apply, cross, Pi.zero_apply, add_zero,
        dite_eq_left (show s+t = p from h), dite_eq_left (show s+1+t=p+1 by omega),
        dite_eq_left (show s+(t+1)=p+1 by omega)] using recurrence_zero p s t h x y
    · simp [dxy, dx, dy, W, cross, show s+t ≠ p by omega,
        show s+1+t ≠ p+1 by omega, show s+(t+1) ≠ p+1 by omega]
  | succ i =>
    by_cases h : s+t = p+(i+1)
    · simp only [dxy, dx, dy, W, Pi.add_apply, cross, swap, dite_eq_left h,
        dite_eq_left (show s+1+t=p+1+(i+1) by omega), dite_eq_left (show s+(t+1)=p+1+(i+1) by omega),
        dite_eq_left (show s+t=p+1+i by omega), dite_eq_left (show t+s=p+1+i by omega)]
      rw [← add_assoc]
      exact recurrence_succ p i s t h x y
    · simp only [dxy, dx, dy, W, Pi.add_apply, cross, swap, dite_eq_right h,
        dite_eq_right (show s+1+t≠p+1+(i+1) by omega), dite_eq_right (show s+(t+1)≠p+1+(i+1) by omega),
        dite_eq_right (show s+t≠p+1+i by omega), dite_eq_right (show t+s≠p+1+i by omega), add_zero]

theorem outside (p i s t : ℕ) (h : p < s ∨ p < t) (x y : F) :
    W p i s t x y = 0 := by
  unfold W
  split
  · exact coeff_over p i s t _ x y h
  · rfl

theorem pad (p i : ℕ) (v : Grid M) :
    boxSum (p+2) (W p i) v = boxSum (p+1) (W p i) v := by
  unfold boxSum
  rw [Finset.sum_range_succ]
  simp only [Finset.sum_range_succ (n := p+1), pair,
    outside p i (p+1) _ (Or.inl (Nat.lt_succ_self p)),
    outside p i _ (p+1) (Or.inr (Nat.lt_succ_self p)), zero_smul,
    Finset.sum_const_zero, add_zero]

theorem horizontal (p i : ℕ) (v : Grid M) :
    boxSum (p+1) (W p i) (ends v) =
      boxSum (p+2) (W (p+1) i) (left v) + boxSum (p+2) (W (p+1) i) (right v) +
        boxSum (p+2) (cross p i) v := by
  rw [← pad, shiftEnds, recGrid, shiftLeft, shiftRight]
  · simp only [boxSum, pair, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · exact fun s => outside _ _ _ _ (Or.inr (Nat.lt_succ_self _))
  · exact fun t => outside _ _ _ _ (Or.inl (Nat.lt_succ_self _))

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
