module

public import HigherToposTheory.Chapter7.WielandGridNormalStep
public import HigherToposTheory.Chapter7.WielandGridNormalRepeat
public import HigherToposTheory.Chapter7.WielandGridNormalCollapse
public import HigherToposTheory.Chapter7.WielandGridPathApplication
public import HigherToposTheory.Chapter7.WielandGridPathBounds

/-! # Degeneracy of a shuffle in the second variable -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridNormal

open GridPath

variable {p q : ℕ}

/-- A repeated value of the second simplex map lifts to a vertical step of the
grid path. Collapsing this step preserves both maps defining the shuffle. -/
theorem collapse_right (a : Grid p q) {k : SimplexCategory} (α : ⦋q⦌ ⟶ k) (h : ¬ Mono α) :
    ∃ θ : ⦋p + q⦌ ⟶ ⦋p + q⦌, ¬ Mono θ ∧ θ ≫ left a = left a ∧
      θ ≫ right a ≫ α = right a ≫ α := by
  obtain ⟨u, v, huv, heq⟩ := repeat_adjacent α h
  obtain ⟨_, h₀, _, hlast⟩ := endpoints a
  obtain ⟨i, j, hij, hi, hj⟩ :=
    crossing a.R a.mr h₀ hlast (stepR a) u (by omega)
  refine collapse (left a) (right a ≫ α) i j hij ?_ ?_
  · change a.L i = a.L j
    have := a.total i
    have := a.total j
    omega
  · change α.toOrderHom (a.R i) = α.toOrderHom (a.R j)
    rw [hi, show a.R j = v from Fin.ext (hj.trans huv)]
    exact heq

end HigherToposTheory.WielandTower.GridNormal
