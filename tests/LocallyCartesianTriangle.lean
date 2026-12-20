module

import HigherToposTheory

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.IntervalCorrespondence SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``exists_isAssociatedRight_of_locallyCartesian,
  ``TriangleEdgeTransport.areHomotopic,
  ``TransportComparison.exists_transportComparison,
  ``TransportComparison.isEquivalence_iff_locallyCartesian,
  ``isCartesianFibration_iff_transportComparisons]

-- Check the actual root-imported endpoints and universe of the transformation.
example {X S : SSet.{u}} {p : X ⟶ S} {σ : (Δ[2] : SSet.{u}) ⟶ S}
    {F : TriangleEdgeTransport p σ 2} {G : TriangleEdgeTransport p σ 0}
    {H : TriangleEdgeTransport p σ 1} {T : ShortTransportTriangle F G}
    (A : TransportComparison T H) :
    let α : TriangleFiber p σ 2 ⊗ Δ[1] ⟶ TriangleFiber p σ 0 := A.naturalTransformation
    intervalFace _ 0 ≫ α = G.map ≫ F.map ∧ intervalFace _ 1 ≫ α = H.map :=
  ⟨A.atSource, A.atTarget⟩
