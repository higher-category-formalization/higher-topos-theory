module

public import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Diagonal weights in the mixed cup comparison

The two equal factors on the diagonal give the coefficient of the triangular
sum over the field of two elements. The same coefficient is detected on the
alternating simplex of the cyclic nerve.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

/-- The diagonal product vanishes when the cup index would be negative. -/
def mixWeight (j s : ℕ) : ZMod 2 :=
  if j ≤ 2 * s then (s.choose (2 * s - j) : ZMod 2) * (s.choose (2 * s - j) : ZMod 2)
  else 0

/-- On the summation range of `triSum`, the diagonal product is its binomial weight. -/
theorem mixWeight_eq (j s : ℕ) (hs : s ≤ j) :
    mixWeight j s = (s.choose (j - s) : ZMod 2) := by
  unfold mixWeight
  split
  · rw [zmod2_mul_self, ← Nat.choose_symm (show j - s ≤ s by omega),
      show s - (j - s) = 2 * s - j by omega]
  · rw [Nat.choose_eq_zero_of_lt (show s < j - s by omega), Nat.cast_zero]

/-- The square of the degree-`s` bar class detects the weight even when `2 * s < j`. -/
theorem mixWeight_bar (j s : ℕ) (hs : s ≤ j) :
    evalAlt (barCocycle2 s ≫ steenrodSq (j - s) s) = mixWeight j s := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2, mul_one, mixWeight_eq j s hs]

end HigherToposTheory.WielandTower
