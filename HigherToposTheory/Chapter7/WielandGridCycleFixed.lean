module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandGridCycleMiss
public import HigherToposTheory.Chapter7.WielandGridCycleAxes

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath

variable {X Y : SSet.{0}}

/-- A restriction avoiding a fixed vertex of the shuffle lies on a coordinate axis. -/
theorem on_axis {p q : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌} {u : X _⦋p⦌} {v : Y _⦋q⦌}
    (hu : Sphere x u) (hv : Sphere y v) (a : Grid p q) (i : Fin (p + q + 1))
    (h : flip a i = a) (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋p + q⦌) (ht : ∀ j, θ.toOrderHom j ≠ i) :
    let w := (X ⊗ Y).map θ.op (shuffle u v a)
    (U x Y).app _ w = w ∨ (V X y).app _ w = w := by
  have face : (X ⊗ Y).map θ.op (shuffle u v a) =
      (X.map (θ ≫ left a).op u, Y.map (θ ≫ right a).op v) := by
    rw [op_comp, op_comp, X.map_comp, Y.map_comp]
    rfl
  rw [face]
  rcases missed a i h n θ ht with hl | hr
  · exact Or.inl (Prod.ext (hu n _ hl).symm rfl)
  · exact Or.inr (Prod.ext rfl (hv n _ hr).symm)

end HigherToposTheory.WielandTower.GridCycle
