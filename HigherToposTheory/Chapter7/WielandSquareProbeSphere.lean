module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Spherical simplices for the degree-two product test

For the shuffle cycle used in HTT Warning 7.2.2.31, each factor has all
three edges constant at a common vertex.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SquareProbe

variable {X : SSet.{0}}

/-- All three faces of the 2-simplex are constant at the vertex `x`. -/
@[expose] def Spherical (x : X _⦋0⦌) (u : X _⦋2⦌) : Prop :=
  ∀ i : Fin 3, X.δ i u = (SSet.const (X := X) x).app _ (X.δ i u)

end HigherToposTheory.WielandTower.SquareProbe
