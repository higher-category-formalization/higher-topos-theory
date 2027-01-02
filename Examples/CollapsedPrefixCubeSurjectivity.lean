module

import HigherToposTheory.Chapter5.CollapsedPrefixCubeQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Concrete target points for both branches of the retained-product
surjectivity argument: the last vertex, and the interior distribution
with weights 1/6, 1/3, 1/2. Keep the old square-fibre examples as well. -/

open Convexity HigherToposTheory.CollapsedPrefixCube
open scoped BigOperators unitInterval

namespace HigherToposTheory.Examples.CollapsedPrefixCubeSurjectivity

private noncomputable def bary (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 6 else if i = 1 then 1 / 3 else 1 / 2

private noncomputable def interiorPoint : StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm bary
  nonneg i := by
    change 0 ≤ bary i
    fin_cases i <;> norm_num [bary]
  total := by
    have h : ∑ i : Fin 3, bary i = 1 := by
      norm_num [Fin.sum_univ_succ, bary]
    simpa [Finsupp.sum_fintype] using h

private theorem interiorPoint_weights (i : Fin 3) :
    interiorPoint.weights i = bary i := rfl

private noncomputable def lastPoint : StdSimplex ℝ (Fin 3) :=
  StdSimplex.single (Fin.last 2)

private theorem lastPoint_boundary : lastPoint ∈ simplexBoundary 2 := by
  refine ⟨0, ?_⟩
  simp [lastPoint, StdSimplex.weights_single]

-- The nonzero remaining mass branch yields an actual interior cube point,
-- with its full ordered barycentric weights (not just an abstract isomorphism).
example : ∃ x : Fin 2 → I,
    quotientHomeomorph 2 (Quotient.mk (setoid 2) x) = interiorPoint ∧
      x ∉ Cube.boundary (Fin 2) ∧ ∀ i : Fin 3, weight x i = bary i := by
  obtain ⟨x, hx⟩ := toSimplex_surjective 2 interiorPoint
  refine ⟨x, (quotientHomeomorph_mk x).trans hx, ?_, fun i => ?_⟩
  · intro hb
    obtain ⟨i, hi⟩ := (toSimplex_mem_boundary_iff x).2 hb
    change (toSimplex 2 x).weights i = 0 at hi
    rw [hx, interiorPoint_weights] at hi
    fin_cases i <;> norm_num [bary] at hi
  · have he := congrArg (fun w : StdSimplex ℝ (Fin 3) => w.weights i) hx
    simpa only [toSimplex_weights, interiorPoint_weights] using he

-- The zero remaining mass branch yields an actual cubical boundary point;
-- the full-cube and boundary quotient charts still commute with the inclusion.
example : ∃ x : Cube.boundary (Fin 2),
    (boundaryQuotientHomeomorph 2 (Quotient.mk (boundarySetoid 2) x)).val = lastPoint ∧
      quotientHomeomorph 2 (boundaryInclusion 2 (Quotient.mk (boundarySetoid 2) x)) = lastPoint := by
  obtain ⟨x, hx⟩ := toSimplex_surjective 2 lastPoint
  let x' : Cube.boundary (Fin 2) :=
    ⟨x, (toSimplex_mem_boundary_iff x).1 (hx.symm ▸ lastPoint_boundary)⟩
  have hq : (boundaryQuotientHomeomorph 2 (Quotient.mk (boundarySetoid 2) x')).val = lastPoint := by
    simpa only [boundaryQuotientHomeomorph_mk, boundaryToSimplex_val] using hx
  exact ⟨x', hq, (boundaryInclusion_square _).trans hq⟩

end HigherToposTheory.Examples.CollapsedPrefixCubeSurjectivity
