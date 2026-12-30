module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps out of `Δ[1]` classifying degenerate and identity edges

Shared lightweight helpers consolidating duplicate copies of `yonedaEquiv_symm_σ_zero` and
`yonedaEquiv_symm_id_edge` across the Book (Hub #3087 item 59, following the recipe by `@Yonoha`
in https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3087#issuecomment-7947487813).

This PR migrates the low-blast-radius mounted duplicates (`Chapter3/CartesianMappingSimplexMarkings`,
`Chapter5/CompactFilteredLifts`, `Examples/EffectiveEpimorphismBaseChange`, and
`Examples/EffectiveEpimorphismPullbacks`) and keeps this module separate from
`Chapter1/StandardSimplexEdges` (2,077 transitive dependents) so downstream warm caches are not
invalidated; the remaining high-fan-out sites (`Chapter2/NCategories`,
`Chapter5/AdjunctionUnitCriterion`, and `Chapter2/CartesianFibrations`) can drop their private
copies in a coordinated batch once this module lands.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The degenerate 1-simplex `s₀(x)`, classified as a map `Δ[1] ⟶ X`, is the constant map at `x`. -/
@[simp]
theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ 0 x) = SSet.const x := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The identity edge `Edge.id x`, classified as a map `Δ[1] ⟶ X`, is the constant map at `x`. -/
@[simp]
theorem yonedaEquiv_symm_id_edge {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  rw [Edge.id_edge, yonedaEquiv_symm_σ_zero]

end HigherToposTheory
