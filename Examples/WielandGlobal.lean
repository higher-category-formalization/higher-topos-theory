module

import HigherToposTheory.Chapter7.WielandReaderCycle
import HigherToposTheory.Chapter7.CyclicNerveCohomology

/-!
# The asymmetric shuffle comparison in degree three

Restrict the degree-three bar cocycle on the alternating 7-simplex
to its eight faces. Faces 1 and 4 already differ on the front tetrahedron.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private noncomputable def barInput : (EM 3) _⦋7⦌ :=
  (barCocycle2 3).app _ (altSimplex 7)

private noncomputable def face (i : Fin 8) : (EM 3) _⦋6⦌ :=
  (EM 3).map (SimplexCategory.δ i).op barInput

-- Omitting vertex 1 doubles the first gap, whereas omitting 4 leaves it unchanged.
example : face 1 ≠ face 4 := by
  intro h
  have e := congrArg (fun c : (EM 3) _⦋6⦌ => c.1.1 (frontFace 3 3)) h
  change barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 1) =
    barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 4) at e
  have v : barInput.1.1 (frontFace 3 3 ≫ SimplexCategory.δ 4) = 1 := by
    rw [barInput, barCocycle2_app_val, barEval_eq_one_iff]
    apply eq_altSimplex_of_edgeLabel_eq_one
    intro j
    rw [b2_map_edgeLabel, altSimplex_map_toAdd]
    fin_cases j <;> rfl
  rw [v, barInput, barCocycle2_app_val, barEval_eq_one_iff] at e
  have d := congrArg (fun y : B2 _⦋3⦌ => edgeLabel y 0) e
  rw [b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_edgeLabel] at d
  exact zero_ne_one d

end HigherToposTheory.WielandTower.FourOp.Specialize
