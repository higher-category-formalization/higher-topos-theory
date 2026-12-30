module

import HigherToposTheory.Chapter3.CatInfinityTriangles

/-!
Narrow-import checks for the 2-simplices of `Cat∞` (HTT Remark 3.0.0.4). Run with
`lake env lean -DwarningAsError=true tests/CatInfinityTrianglesImports.lean` after building the
Book. See `Examples/CatInfinity.lean` for a concrete 2-simplex.

This file is itself a module, so it sees only what
`HigherToposTheory.Chapter3.CatInfinityTriangles` exports publicly.
-/

open CategoryTheory MonoidalClosed HigherToposTheory SSet
open scoped Simplicial

universe u

namespace CatInfinityTrianglesImportTests

noncomputable section

-- The statements only mention the public API of `CatInfinity`, so they elaborate from this
-- import alone.
example (b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {h : C₀.1 ⟶ C₂.1}
    (hf : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hh : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv C₀ C₂).symm h).val) :
    {σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} // (boundary 2).ι ≫ σ = b} ≃
      Edge ((catInfinity.homVertexEquiv C₀ C₂).symm h)
        ((catInfinity.homVertexEquiv C₀ C₂).symm (f ≫ g)) :=
  catInfinity.twoSimplexEquiv b hf hg hh

end

end CatInfinityTrianglesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.catInfinity.exists_boundary_functors,
  ``HigherToposTheory.catInfinity.twoSimplexEquiv,
  ``HigherToposTheory.catInfinity.twoSimplexEquiv_apply_edge,
  ``HigherToposTheory.catInfinity.twoSimplexEquiv_apply_edge_heq,
  ``HigherToposTheory.catInfinity.exists_twoSimplex_iff,
  ``HigherToposTheory.catInfinity.homVertexEquiv_symm_comp]
