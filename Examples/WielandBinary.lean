module

import HigherToposTheory.Chapter7.WielandBinaryLaw
import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Binary differential on the standard interval
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod SimplicialEilenbergMacLane
noncomputable section
variable {m : SimplexCategory} {p q N s d e : ℕ}
open Swap

example (s : ℕ) (x : ZMod 2) :
    (B ⦋1⦌).d (1+(s+1)) (1+s) (innerCut (s+1) x (𝟙 ⦋1⦌)) +
      ((B ⦋1⦌).XIsoOfEq (show 0+(s+1)=1+s by omega)).hom
        (innerCut (s+1) x (SimplexCategory.δ (0 : Fin 2)) +
         innerCut (s+1) x (SimplexCategory.δ (1 : Fin 2))) =
      innerCut s 0 (𝟙 ⦋1⦌) + innerCut s 1 (𝟙 ⦋1⦌) := by
  have h := inner_d_succ s x (𝟙 ⦋1⦌)
  rw [Fin.sum_univ_two] at h
  simpa only [Category.comp_id] using h

end

end HigherToposTheory.WielandTower.FourOp.Specialize
