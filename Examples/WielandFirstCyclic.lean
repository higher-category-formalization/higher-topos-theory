module

import HigherToposTheory.Chapter7.WielandCyclicSquare

/-! First-index Adem relations below the top degree on the cyclic nerve.
The intermediate squares evaluate to one on the alternating simplex in both cases. -/

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod

-- Sq¹ Sq² agrees with Sq³ on the degree-three generator and survives in degree six.
example :
    evalAlt (barCocycle2 3 ≫ steenrodSq 2 3) = 1 ∧
    (barCocycle2 3 ≫ steenrodSq 2 3) ≫ steenrodSq 1 5 =
      barCocycle2 3 ≫ steenrodSq 3 3 ∧
    evalAlt (barCocycle2 3 ≫ steenrodSq 3 3) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_steenrodSq, evalAlt_barCocycle2,
    barCocycle2_comp_steenrodSq, show (Nat.choose 3 2 : ZMod 2) = 1 by decide,
    smulCocycle_one, barCocycle2_comp_steenrodSq, barCocycle2_comp_steenrodSq]
  exact ⟨by decide, rfl, by decide⟩

-- Sq¹ kills Sq³ on the degree-seven generator, although Sq⁴ itself is nonzero.
example :
    evalAlt (barCocycle2 7 ≫ steenrodSq 3 7) = 1 ∧
    (barCocycle2 7 ≫ steenrodSq 3 7) ≫ steenrodSq 1 10 = emZero 11 ∧
    evalAlt (barCocycle2 7 ≫ steenrodSq 4 7) = 1 := by
  rw [evalAlt_steenrodSq, evalAlt_steenrodSq, evalAlt_barCocycle2,
    barCocycle2_comp_steenrodSq, show (Nat.choose 7 3 : ZMod 2) = 1 by decide,
    smulCocycle_one, barCocycle2_comp_steenrodSq,
    show (Nat.choose 10 1 : ZMod 2) = 0 by decide, smulCocycle_zero]
  exact ⟨by decide, rfl, by decide⟩

end HigherToposTheory.WielandTower
