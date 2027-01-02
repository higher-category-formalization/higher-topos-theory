module

import HigherToposTheory.Chapter7.SimplexGradedFrontier
import Mathlib.Tactic.FinCases

open Set Topology Convexity
open HigherToposTheory.SimplexFrontier
open HigherToposTheory.GradedFrontier

namespace HigherToposTheory.Examples.SimplexGradedFrontierMoving
noncomputable section

private def edge12 : StdSimplex ℝ (Fin 3) :=
  StdSimplex.duple 1 2 (s := (1:ℝ)/3) (t := (2:ℝ)/3) (by norm_num) (by norm_num) (by norm_num)

private theorem support_edge12 : edge12.weights.support = {1, 2} := by
  ext i
  fin_cases i <;> norm_num [edge12, Finsupp.mem_support_iff, Finsupp.single_apply, Fin.ext_iff]

private theorem inside12 : (StdSimplex.single (R:=ℝ) (1 : Fin 3)).weights.support ⊆
    edge12.weights.support := by
  rw [support_edge12]
  simp

-- Actual segment moves on the other edge, with both active vertices at every positive time.
theorem positive_segment_support (t : unitInterval) (ht : 0 < t) :
    (segment (StdSimplex.single (R:=ℝ) (1 : Fin 3)) edge12 t).weights.support = {1, 2} := by
  rw [segment_support _ _ inside12 t ht, support_edge12]

-- Time zero is a genuine countercontrol: the strict positivity hypothesis is needed.
theorem zero_segment_not_full_edge :
    (segment (StdSimplex.single (R:=ℝ) (1 : Fin 3)) edge12 0).weights.support ≠ {1, 2} := by
  have hzero : segment (StdSimplex.single (R:=ℝ) (1 : Fin 3)) edge12 0 =
      StdSimplex.single (R:=ℝ) (1 : Fin 3) := by simp [segment]
  rw [hzero, StdSimplex.weights_single, Finsupp.support_single _ (one_ne_zero' ℝ)]
  decide

theorem moving_face_closed : IsClosed (closedFace ({1, 2} : Finset (Fin 3))) := closedFace_isClosed _

theorem incident_vertex_in_face : StdSimplex.single (R:=ℝ) (1 : Fin 3) ∈ closedFace ({1, 2} : Finset (Fin 3)) := by
  change (StdSimplex.single (R:=ℝ) (1 : Fin 3)).weights.support ⊆ _
  simp

theorem outside_vertex_not_in_face : StdSimplex.single (R:=ℝ) (0 : Fin 3) ∉ closedFace ({1, 2} : Finset (Fin 3)) := by
  change ¬ (StdSimplex.single (R:=ℝ) (0 : Fin 3)).weights.support ⊆ _
  simp

end
end HigherToposTheory.Examples.SimplexGradedFrontierMoving
