module

public import HigherToposTheory.Chapter7.WielandWeightedShift

/-!
# The differential on three nested binary operations
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

variable {A : Target} (B : Nested A) (ρ : Exchange.S → (A ⟶ A))

def grid (n k : ℕ) (z : F) : Grid (R ⟶ A.X n) := fun s t x y =>
  if h : k+(s+t)=n then B n k s t h z x y else 0

def Faces : Prop := ∀ (n k s t : ℕ) (h : k+(s+t)=n+1) (z x y : F),
  B (n+1) k s t h z x y ≫ A.d (n+1) n =
    (if k = 0 then 0 else grid B n (k-1) z s t x y + grid B n (k-1) (z+1) s t x y) +
    (left (grid B n k z) s t x y + right (grid B n k z) s t x y)

def Diagonal : Prop := ∀ n k s t h z x y,
  B n k s t h z x y ≫ (ρ a).f n = B n k s t h z (x+1) (y+1)

def inner (n p i : ℕ) : R ⟶ A.X n :=
  let v := grid B n (n+1-p-i) i
  boxSum (p+1) (W p i) (left v) + boxSum (p+1) (W p i) (right v)

theorem rowDiff (hf : Faces B) (n p i : ℕ) (hp : p ≤ n+1) (hi : i ≤ n+1-p) :
    row B (n+1) p i i ≫ A.d (n+1) n = outer B n p i + inner B n p i := by
  unfold Faces at hf
  unfold row outer slice inner boxSum
  rw [dite_eq_left hp]
  simp only [Preadditive.sum_comp]
  by_cases hn : p ≤ n
  · rw [dite_eq_left hn]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : s+t = p+i
    · rw [dite_eq_left (And.intro h hi)]
      by_cases ht : i ≤ n-p
      · rw [dite_eq_left (And.intro h ht)]
        simp only [pair, W, dite_eq_left h, Preadditive.sum_comp, Linear.smul_comp,
          ← Finset.sum_add_distrib, hf, ite_eq_right (show n+1-p-i ≠ 0 by omega),
          show n+1-p-i-1 = n-p-i by omega, smul_add]
        unfold grid
        simp only [dite_eq_left (show n-p-i+(s+t)=n by omega)]
      · simp only [dite_eq_right (show ¬ (s+t=p+i ∧ i ≤ n-p) by omega), zero_add,
          pair, W, dite_eq_left h, Preadditive.sum_comp, Linear.smul_comp, hf,
          show n+1-p-i = 0 by omega, ↓reduceIte, smul_add, Finset.sum_add_distrib]
    · simp [h, W, pair]
  · rw [dite_eq_right hn, zero_add]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : s+t=p+i
    · rw [dite_eq_left (And.intro h hi)]
      simp only [pair, W, dite_eq_left h, Preadditive.sum_comp, Linear.smul_comp, hf,
        show n+1-p-i = 0 by omega, ↓reduceIte, zero_add, smul_add, Finset.sum_add_distrib]
    · simp [h, W, pair]

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
