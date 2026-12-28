module

public import HigherToposTheory.Chapter7.WielandGridPathApplication
import HigherToposTheory.Chapter7.WielandGridPathBounds
import HigherToposTheory.Chapter7.WielandGridNormalStep
import HigherToposTheory.Chapter7.WielandGridNormalRepeat
import HigherToposTheory.Chapter7.WielandGridNormalCollapse

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridNormal

open GridPath

variable {p q : ℕ}

/-- A step repeated by the first simplex map lifts to a horizontal step
of the grid path. Collapsing it preserves both coordinates of the shuffle. -/
theorem collapse_left (a : Grid p q) {k : SimplexCategory} (α : ⦋p⦌ ⟶ k) (h : ¬ Mono α) :
    ∃ θ : ⦋p + q⦌ ⟶ ⦋p + q⦌, ¬ Mono θ ∧
      θ ≫ left a ≫ α = left a ≫ α ∧ θ ≫ right a = right a := by
  obtain ⟨u, v, huv, heq⟩ := repeat_adjacent α h
  obtain ⟨hz, _, he, _⟩ := endpoints a
  obtain ⟨i, j, hij, hi, hj⟩ := crossing a.L a.ml hz he (stepL a) u (by omega)
  refine collapse (left a ≫ α) (right a) i j hij ?_ ?_
  · change α.toOrderHom (a.L i) = α.toOrderHom (a.L j)
    rw [hi, show a.L j = v from Fin.ext (hj.trans huv)]
    exact heq
  · change a.R i = a.R j
    have ti := a.total i
    have tj := a.total j
    omega

end HigherToposTheory.WielandTower.GridNormal
