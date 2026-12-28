module

public import HigherToposTheory.Chapter7.WielandMixDiagonal
public import HigherToposTheory.Chapter7.WielandMixWeight

/-!
# Diagonal rows of the binomial comparison

We add the selected diagonal maps before passing to cohomology. Evaluating a row
on a simplex gives the weighted sum of the underlying normalized cochains.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The first `r` terms of row `j`, with coefficients in the field of two elements. -/
noncomputable def mixPartial (b n j : ℕ) : ℕ → (EM n ⟶ EM (n + b + 2))
  | 0 => emZero _
  | s + 1 => emAdd (mixPartial b n j s)
      (if mixWeight j s = 0 then emZero _ else mixDiagonal b n s)

/-- Row `j` includes the diagonal terms with indices from zero through `j`. -/
noncomputable def mixRow (b n j : ℕ) : EM n ⟶ EM (n + b + 2) :=
  mixPartial b n j (j + 1)

theorem mixRow_sum (b n j : ℕ) {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m) :
    ((mixRow b n j).app m x).1.1 =
      ∑ s ∈ Finset.range (j + 1), mixWeight j s • ((mixDiagonal b n s).app m x).1.1 := by
  unfold mixRow
  generalize j + 1 = r
  induction r with
  | zero => rw [mixPartial, emZero_app_val, Finset.range_zero, Finset.sum_empty]
  | succ s ih =>
    rw [mixPartial, emAdd_app_val, ih, Finset.sum_range_succ]
    rcases ClassifyingSteenrod.zmod2_eq_zero_or_one (mixWeight j s) with h | h
    · rw [ite_eq_left h, emZero_app_val, h]
      exact congrArg (_ + ·) (funext fun _ ↦ (zero_mul _).symm)
    · rw [h, ite_eq_right one_ne_zero, one_smul]

end HigherToposTheory.WielandTower
