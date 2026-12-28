module

public import HigherToposTheory.Chapter7.WielandGridCycleData

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Flipping a grid path preserves every restriction of its shuffle that
avoids the marked vertex. -/
theorem paired (u : X _⦋p⦌) (v : Y _⦋q⦌) (a : Grid p q) (i : Fin (p + q + 1))
    (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋p + q⦌) (ht : ∀ j, θ.toOrderHom j ≠ i) :
    (X ⊗ Y).map θ.op (shuffle u v (flip a i)) = (X ⊗ Y).map θ.op (shuffle u v a) := by
  obtain ⟨hl, hr⟩ := equal_face (same a i) n θ ht
  apply Prod.ext
  · simpa only [op_comp, Functor.map_comp_apply] using!
      congrArg (fun f : ⦋n⦌ ⟶ ⦋p⦌ => X.map f.op u) hl.symm
  · simpa only [op_comp, Functor.map_comp_apply] using!
      congrArg (fun f : ⦋n⦌ ⟶ ⦋q⦌ => Y.map f.op v) hr.symm

end HigherToposTheory.WielandTower.GridCycle
