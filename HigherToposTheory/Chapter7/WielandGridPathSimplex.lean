module

public import HigherToposTheory.Chapter7.WielandGridPathData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

/-- The first projection of the simplex traced by a grid path. -/
@[expose] def left (a : Grid p q) : ⦋p + q⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom ⟨a.L, a.ml⟩

/-- The second projection of the simplex traced by a grid path. -/
@[expose] def right (a : Grid p q) : ⦋p + q⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.mkHom ⟨a.R, a.mr⟩

/-- Paths agreeing away from the marked vertex have the same projections
along every simplex map that avoids that vertex. -/
theorem equal_face {a b : Grid p q} {i : Fin (p + q + 1)} (h : Same a b i)
    (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋p + q⦌) (ht : ∀ j, θ.toOrderHom j ≠ i) :
    θ ≫ left a = θ ≫ left b ∧ θ ≫ right a = θ ≫ right b := by
  constructor
  · ext j : 3
    exact (h _ (ht j)).1
  · ext j : 3
    exact (h _ (ht j)).2

end HigherToposTheory.WielandTower.GridPath
