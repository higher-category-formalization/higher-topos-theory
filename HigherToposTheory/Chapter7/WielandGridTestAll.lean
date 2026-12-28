module

public import HigherToposTheory.Chapter7.WielandGridCycleData

/-!
# Spherical simplices in the grid test

When all simplices in the preceding dimension agree, every restriction
missing a vertex factors through a constant face.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

open GridCycle

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- A unique `n`-simplex makes every `(n+1)`-simplex spherical at `x`. -/
theorem all_spherical (h : Subsingleton (X _⦋n⦌)) (s : X _⦋n+1⦌) : Sphere x s := by
  intro m θ hθ
  obtain ⟨i, q, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hθ
  rw [op_comp, Functor.map_comp_apply, NatTrans.naturality_apply]
  exact congrArg (X.map q.op) (h.elim _ _)

end HigherToposTheory.WielandTower.GridTest
