module

import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter2.CartesianFibrations

/-! Witnesses for the comparison of pullback-square encodings. A degenerate edge of `Fun(Δ¹, C)` is
Cartesian for target evaluation, so its square is a pullback square, and so is its restriction to
`Δ⁰ ⋆ N(FaceCospan)`. -/

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

/-- The square of a degenerate edge of `Fun(Δ¹, C)`, constant along the edge direction, is a
pullback square. -/
example {C : SSet.{0}} [C.Quasicategory] (v : ((ihom (Δ[1] : SSet.{0})).obj C) _⦋0⦌) :
    IsPullbackSquare (uncurry (SSet.const v : (Δ[1] : SSet.{0}) ⟶ (ihom Δ[1]).obj C)) := by
  have : SSet.InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 (isPCartesianEdge_const _ v)

/-- The same square, read on `Δ⁰ ⋆ N(FaceCospan)`, is a limit diagram. -/
example {C : SSet.{0}} [C.Quasicategory] (v : ((ihom (Δ[1] : SSet.{0})).obj C) _⦋0⦌) :
    IsLimitDiagram (faceSquareShapeIso.hom ≫
      uncurry (SSet.const v : (Δ[1] : SSet.{0}) ⟶ (ihom Δ[1]).obj C)) := by
  have : SSet.InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso _).1
    (isPCartesianEdge_const _ v)

end HigherToposTheory.Examples
