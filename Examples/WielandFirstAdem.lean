module

import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandFirstAdem

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod

-- The first square evaluates to one on the alternating 2-simplex.
private lemma firstSquare_eval : evalAlt (barCocycle2 1 ≫ steenrodSq 1 1) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_barCocycle2, Nat.choose_self, Nat.cast_one, mul_one]

-- In particular the first square is nonzero even up to homotopy.
example : ¬ Nonempty (SSet.Homotopy (barCocycle2 1 ≫ steenrodSq 1 1) (emZero 2)) := by
  rintro ⟨H⟩
  exact one_ne_zero (firstSquare_eval.symm.trans (evalAlt_eq_of_homotopy H))

-- The second application contracts while fixing the unique vertex of B2.
example : RelCylinder (.ofSimplex b2)
    (barCocycle2 1 ≫ steenrodSq 1 1 ≫ steenrodSq 1 2) (emZero 3) := by
  apply sqOne_sqOne_relative
  rw [SSet.Subcomplex.ofSimplex_ι, SSet.const_comp]
  rfl

end HigherToposTheory.WielandTower
