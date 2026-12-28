module

import HigherToposTheory.Chapter7.CyclicNerveCohomology
import HigherToposTheory.Chapter7.WielandAWTop

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod

-- The top square of the cyclic generator evaluates to one in every degree.
private lemma topSquare_eval (n : ℕ) :
    evalAlt (barCocycle2 n ≫ steenrodSq n n) = 1 := by
  rw [steenrodSq_top_cup, barCocycle2_cup0, evalAlt_barCocycle2]

example (n : ℕ) :
    ¬ Nonempty (SSet.Homotopy (barCocycle2 n ≫ steenrodSq n n) (emZero (n + n))) := by
  rintro ⟨H⟩
  exact one_ne_zero ((topSquare_eval n).symm.trans (evalAlt_eq_of_homotopy H))

end HigherToposTheory.WielandTower
