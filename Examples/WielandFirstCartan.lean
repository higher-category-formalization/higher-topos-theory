module

import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandFirstTop

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod

-- On B₂ only the square of the degree-one factor contributes.
example :
    let a := barCocycle2 1
    let b := barCocycle2 2
    let total := cupKCocycles a b ≫ steenrodSq 1 3
    let left := cupKCocycles (a ≫ steenrodSq 1 1) b
    let right := cupKCocycles a (b ≫ steenrodSq 1 2)
    total = emAdd left right ∧ evalAlt total = 1 ∧ evalAlt left = 1 ∧ evalAlt right = 0 := by
  intro a b total left right
  have law : total = emAdd left right := sqOne_cup a b
  have ht : evalAlt total = 1 := by
    unfold total a b
    rw [barCocycle2_cup0, evalAlt_steenrodSq, evalAlt_barCocycle2, mul_one]
    decide
  have hl : evalAlt left = 1 := by
    unfold left a b
    rw [steenrodSq_top_cup, barCocycle2_cup0, barCocycle2_cup0, evalAlt_barCocycle2]
  refine ⟨law, ht, hl, ?_⟩
  rw [law] at ht
  change evalAlt left + evalAlt right = 1 at ht
  exact add_left_cancel (ht.trans (hl.symm.trans (add_zero _).symm))

end HigherToposTheory.WielandTower
