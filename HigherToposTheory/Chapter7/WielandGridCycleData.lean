module

public import HigherToposTheory.Chapter7.WielandGridPathApplication
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Shuffles of spherical simplices

A grid path selects a simplex in the product. If a face misses a vertex in
one projection, the sphere condition makes that coordinate constant.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Pull back the two simplices along the projections of the grid path. -/
@[expose] def shuffle (u : X _⦋p⦌) (v : Y _⦋q⦌) (a : Grid p q) : (X ⊗ Y) _⦋p + q⦌ :=
  (X.map (left a).op u, Y.map (right a).op v)

/-- Every restriction of the simplex that misses a vertex is constant at `x`. -/
@[expose] def Sphere (x : X _⦋0⦌) (u : X _⦋p⦌) : Prop :=
  ∀ (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋p⦌), ¬ Function.Surjective θ.toOrderHom →
    X.map θ.op u = (SSet.const (X := X) x).app _ (X.map θ.op u)

end HigherToposTheory.WielandTower.GridCycle
