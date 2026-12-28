import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Steenrod squares on the mod-two cyclic nerve

The bar generator has coefficient one even in degree zero. A pointed
representative in degree zero must instead have coefficient zero.
-/

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

example (n : ℕ) : evalAlt (barCocycle2 n ≫ steenrodSq 0 n) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2, Nat.choose_zero_right, Nat.cast_one, mul_one]

example (n : ℕ) : evalAlt (barCocycle2 n ≫ steenrodSq n n) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2, Nat.choose_self, Nat.cast_one, mul_one]

example (n i : ℕ) (h : n < i) : evalAlt (barCocycle2 n ≫ steenrodSq i n) = 0 := by
  rw [evalAlt_steenrodSq, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

-- Both indices are internal. The coefficients are 3 and 6 modulo two.
example : evalAlt (barCocycle2 3 ≫ steenrodSq 2 3) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2]
  decide

example : evalAlt (barCocycle2 4 ≫ steenrodSq 2 4) = 0 := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2]
  decide

example : realizeCoefficient 0 ⟨0, by simp⟩ ≫ steenrodSq 0 0 =
    realizeCoefficient 0 ⟨0, by simp⟩ := by
  apply realizeCoefficient_steenrodSq
  decide

-- All squares preserve the pointed zero input, including Sq⁰ in degree zero.
example (n i : ℕ) : realizeCoefficient n ⟨0, by simp⟩ ≫ steenrodSq i n =
    realizeCoefficient (n + i) ⟨0, by simp⟩ := by
  apply realizeCoefficient_steenrodSq
  exact (mul_zero _).symm

-- Check the two internal squares as equalities of pointed representatives.
example : realizeCoefficient 3 ⟨1, by simp⟩ ≫ steenrodSq 2 3 =
    realizeCoefficient 5 ⟨1, by simp⟩ := by
  apply realizeCoefficient_steenrodSq
  decide

example : realizeCoefficient 4 ⟨1, by simp⟩ ≫ steenrodSq 2 4 =
    realizeCoefficient 6 ⟨0, by simp⟩ := by
  apply realizeCoefficient_steenrodSq
  decide

end HigherToposTheory.WielandTower
