module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import LeanFormalizations.Quasicategories.FinalObjects

/-!
# Edges from one-dimensional boundary fillers

For the low-degree calculation in HTT Warning 7.2.2.31, we need an edge
from the chosen base vertex to each vertex of the input simplicial set.
-/

public section

open CategoryTheory SSet Simplicial LeanFormalizations.Quasicategories

namespace HigherToposTheory.WielandTower.LowFill

/-- Filling every one-dimensional boundary joins any ordered pair of vertices. -/
theorem edges (X : SSet.{0})
    (h : ∀ a : (∂Δ[1] : SSet.{0}) ⟶ X, ∃ b : Δ[1] ⟶ X, (boundary 1).ι ≫ b = a)
    (x y : X _⦋0⦌) : ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = y := by
  obtain ⟨b, hb⟩ := h (boundaryOneOfVertices x y)
  have face (i : Fin 2) : X.δ i (SSet.yonedaEquiv b) = if i = 0 then y else x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, hb]
    have hi := boundaryOneOfVertices_face (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) i
    simp only [Equiv.apply_symm_apply] at hi
    rw [hi, apply_ite SSet.yonedaEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨SSet.yonedaEquiv b, face 1, face 0⟩

end HigherToposTheory.WielandTower.LowFill
