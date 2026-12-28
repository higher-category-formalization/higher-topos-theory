module

public import HigherToposTheory.Chapter7.WielandTetraBits
public import HigherToposTheory.Chapter7.WielandEdgeWord
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandMergedEdge
import HigherToposTheory.Chapter7.WielandNormalizedEvaluate
import HigherToposTheory.Chapter7.WielandOneCollapse
import HigherToposTheory.Chapter7.WielandOneSpine

/-!
# A cycle detecting the square in degree one

For HTT Warning 7.2.2.31, the word `11` has equal outer faces and a
degenerate middle face. Evaluation on it therefore kills coboundaries.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The two-simplex with both consecutive edges labelled one is a mod-two cycle. -/
theorem one_square_cycle (c : EM 1 ⟶ cochains (ZMod 2) 1) :
    emEval (c ≫ coboundaryToCocycles (ZMod 2) 1) (edgeWord (fun _ : Fin 2 => 1)) = 0 := by
  let a : Fin 2 → ZMod 2 := fun _ => 1
  let face := fun j : Fin 3 => (EM 1).map (SimplexCategory.δ j).op (edgeWord a)
  have outer : face 2 = face 0 := by
    apply one_spine_ext
    intro i
    change (edgeWord a).1.1 (SimplexCategory.mkOfSucc i ≫ SimplexCategory.δ (Fin.last 2)) =
      (edgeWord a).1.1 (SimplexCategory.mkOfSucc i ≫ SimplexCategory.δ 0)
    rw [SimplexCategory.mkOfSucc_δ_lt (Fin.castSucc_lt_last i.succ),
      SimplexCategory.mkOfSucc_δ_gt (i := i) (j := 0) (by simp),
      edgeWord_edge, edgeWord_edge]
  have middle : (face 1).1.1 (SimplexCategory.mkOfSucc 0) = 0 :=
    (merged_edge a (0 : Fin 1)).trans (CharTwo.add_self_eq_zero _)
  obtain ⟨θ, hn, he⟩ := one_collapse (face 1) 0 middle
  rw [boundary_evaluation, Fin.sum_univ_three]
  change (c.app _ (face 0)).1 (𝟙 _) + (c.app _ (face 1)).1 (𝟙 _) +
    (c.app _ (face 2)).1 (𝟙 _) = 0
  rw [normalized_evaluate c _ θ hn he, add_zero, outer, CharTwo.add_self_eq_zero]

end HigherToposTheory.WielandTower
