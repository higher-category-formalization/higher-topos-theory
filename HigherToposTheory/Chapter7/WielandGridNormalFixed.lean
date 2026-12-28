module

public import HigherToposTheory.Chapter7.WielandNormalizedCochain
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

public section

open CategoryTheory Opposite SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridNormal

variable {X Y : SSet.{0}}

/-- A common non-monic reparametrization fixing both projections forces the
normalized cochain to vanish on the pair. -/
theorem eval_zero {n : ℕ} (c : NC (X ⊗ Y) n) {k l : SimplexCategory}
    (u : X.obj (op k)) (v : Y.obj (op l)) (α : ⦋n⦌ ⟶ k) (β : ⦋n⦌ ⟶ l)
    (θ : ⦋n⦌ ⟶ ⦋n⦌) (ht : ¬ Mono θ) (ha : θ ≫ α = α) (hb : θ ≫ β = β) :
    c.val (X.map α.op u, Y.map β.op v) = 0 := by
  have h := c.property _ (X.map α.op u, Y.map β.op v) θ ht
  change c.val (X.map θ.op (X.map α.op u), Y.map θ.op (Y.map β.op v)) = 0 at h
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ha, hb] at h

end HigherToposTheory.WielandTower.GridNormal
