module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedCochain
import HigherToposTheory.Chapter7.WielandOneTriangle

/-!
# Low-degree cocycles on edges and triangles

For HTT Warning 7.2.2.31, these equations allow integration along edges
from a chosen vertex when the relevant boundaries admit fillers.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open SimplicialEilenbergMacLane

variable {X : SSet.{0}}

private lemma eval_face {m : ℕ} (f : X ⟶ EM m) (t : X _⦋m + 1⦌) (i : Fin (m + 2)) :
    emEval f (X.δ i t) = (f.app _ t).val.val (SimplexCategory.δ i) :=
  cochain_eval_map (f ≫ (cocycles (ZMod 2) m).ι) t (SimplexCategory.δ i)

/-- The value on the last edge is the difference of the two values from vertex zero. -/
theorem cycle (f : X ⟶ EM 1) (t : X _⦋2⦌) :
    emEval f (X.δ 0 t) = emEval f (X.δ 1 t) - emEval f (X.δ 2 t) := by
  rw [eval_face, eval_face, eval_face, eq_sub_iff_add_eq, add_comm]
  convert (one_triangle (f.app _ t) 0 1 2 (by decide) (by decide)).symm using 3
  all_goals exact SimplexCategory.Hom.ext_one_left _ _

/-- A degree-zero cocycle has the same value at both ends of an edge. -/
theorem constant_edge (f : X ⟶ EM 0) (e : X _⦋1⦌) :
    emEval f (X.δ 0 e) = emEval f (X.δ 1 e) := by
  rw [eval_face, eval_face, ← sub_eq_zero]
  have h := congrFun ((mem_cocycles_iff (f.app _ e).val).mp (f.app _ e).property) (𝟙 _)
  simpa [cobdry, Fin.sum_univ_two, sub_eq_add_neg] using h

end HigherToposTheory.WielandTower.LowFill
