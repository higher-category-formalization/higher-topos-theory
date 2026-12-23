module

import HigherToposTheory.Chapter6.SquareShapeCharts

/-! The comparison of the two charts of the square shape is available from its own light module,
without `Chapter6/SquareShapeComparison`, and the vertices of `Δ¹ ⊗ Δ¹` unfold for a public
caller. -/

open CategoryTheory MonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

example (i j : Fin 2) :
    squareShapeVertex.{u} i j =
      (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm j) := rfl

example : List Lean.Name := [``squareShapeVertex, ``horn22LeftConeIsoSquare_hom_eq]
