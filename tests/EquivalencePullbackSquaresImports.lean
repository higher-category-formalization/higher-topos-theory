module

import HigherToposTheory

/-!
Visibility checks for `HigherToposTheory.Chapter6.EquivalencePullbackSquares` through the root
import. The file is a `module`, so it sees only what the root import exposes.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace EquivalencePullbackSquaresImportTests

example : List Lean.Name :=
  [``isCartesianEdge_arrowTarget_iff_isEquivalenceEdge,
    ``isPullbackSquare_iff_isEquivalenceEdge_ι₀, ``isPullbackSquare_of_isEquivalenceEdge_ι,
    ``isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero,
    ``isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint,
    ``isPushoutSquare_iff_isPullbackSquare_op, ``isPushoutSquare_iff_isEquivalenceEdge_ι₁,
    ``isPushoutSquare_of_isEquivalenceEdge_ι,
    ``isPushoutSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_one,
    ``isPushoutSquare_of_isEquivalenceEdge_leftCylinderEndpoint]

/-- The hypotheses are classes in the homotopy category: `IsEquivalenceEdge` unfolds through the
root import, so such a class is accepted directly. -/
example {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (SSet.ι₀ ≫ σ))))) :
    IsEquivalenceEdge (SSet.ι₀ ≫ σ) :=
  h

/-- The edges along the second factor are the edges `(i, 0) ⟶ (i, 1)`: the definition of
`leftCylinderEndpoint` is exposed. -/
example (i : Fin 2) :
    leftCylinderEndpoint.{u} i Δ[1] =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) :=
  rfl

end EquivalencePullbackSquaresImportTests
