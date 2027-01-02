module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps between the simplices `Δ[0]` and `Δ[1]`

Two facts about the standard simplices `Δ[0]` and `Δ[1]` that several chapters use. Every map
`Δ[1] ⟶ Δ[1]` is the identity or a constant map at a vertex
(`stdSimplex_one_edge_eq_id_or_const`), and the two vertex inclusions `δ 0, δ 1 : Δ[0] ⟶ Δ[1]`
differ (`stdSimplex_δ_zero_ne_δ_one`). The module imports only the Mathlib standard simplices.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The two vertex inclusions `δ 0, δ 1 : Δ[0] ⟶ Δ[1]` are different. -/
theorem stdSimplex_δ_zero_ne_δ_one :
    (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ SSet.stdSimplex.δ 1 := by
  decide

/-- Every map `Δ[1] ⟶ Δ[1]` is the identity or constant at one of the two vertices. -/
theorem stdSimplex_one_edge_eq_id_or_const (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    g = 𝟙 _ ∨ ∃ i : Fin 2, g = SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective g
  rcases SimplexCategory.eq_of_one_to_one f with ⟨i, rfl⟩ | rfl
  · refine Or.inr ⟨i, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_map]
    exact SSet.stdSimplex.ext _ _ (fun _ ↦ rfl)
  · exact Or.inl (CategoryTheory.Functor.map_id _ _)

end HigherToposTheory
