module

import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct` gives the fiber product
of HTT Proposition 7.3.2.12 in `RTop`. It applies to the intersection of two closed subtopoi.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ClosedComplementSubtopos MonoidalCategory
open HigherToposTheory.ClosedSubtoposFiberProduct HigherToposTheory.ProperGeometricMorphisms
open Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isPullbackSquare_of_closedSubtopos_sides,
    ``isLeftAdjointableToposSquare_of_closedSubtopos_sides,
    ``exists_isPullbackSquare_closedSubtopos]

/-- The fiber product of the closed subtopoi at two objects `U` and `V` of an ∞-topos `X` over `X`:
apply the proposition to the inclusion of `X/V`. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (U V : X _⦋0⦌)
    [(closedSubtopos X V : SSet.{u + 1}).Quasicategory]
    (j' : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1}) X)
    {i : GeometricMorphism.{u, u + 1} (closedSubtopos (closedSubtopos X V : SSet.{u + 1})
      (j'.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1}) (closedSubtopos X V : SSet.{u + 1})}
    {j : GeometricMorphism.{u, u + 1} (closedSubtopos X U : SSet.{u + 1}) X}
    {r : GeometricMorphism.{u, u + 1} (closedSubtopos (closedSubtopos X V : SSet.{u + 1})
      (j'.inverseImage.app (op ⦋0⦌) U) : SSet.{u + 1}) (closedSubtopos X U : SSet.{u + 1})}
    (hi : i.pushforward = (closedSubtopos _ (j'.inverseImage.app (op ⦋0⦌) U)).ι)
    (hj : j.pushforward = (closedSubtopos X U).ι)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hTop : squareTopEdge σ = geometricMorphismEdge r)
    (hBot : squareBottomEdge σ = geometricMorphismEdge j')
    (hLeft : squareLeftEdge σ = geometricMorphismEdge i)
    (hRight : squareRightEdge σ = geometricMorphismEdge j) : IsPullbackSquare σ :=
  isPullbackSquare_of_closedSubtopos_sides j' U hi hj hTop hBot hLeft hRight
