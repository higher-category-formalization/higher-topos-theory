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

/-- A pullback missing a vertex factors through a constant edge, so every
endomorphism of the 3-simplex fixes it. -/
theorem spherical_map {x : X _⦋0⦌} {u : X _⦋2⦌} (h : Spherical x u)
    (p : ⦋3⦌ ⟶ ⦋2⦌) (hp : ¬ Function.Surjective p.toOrderHom) (θ : ⦋3⦌ ⟶ ⦋3⦌) :
    X.map θ.op (X.map p.op u) = X.map p.op u := by
  obtain ⟨i, q, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective p hp
  rw [op_comp, Functor.map_comp_apply]
  change X.map θ.op (X.map q.op (X.δ i u)) = X.map q.op (X.δ i u)
  rw [h i, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  rfl

end HigherToposTheory.WielandTower.SquareProbe
