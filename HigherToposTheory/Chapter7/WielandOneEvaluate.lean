module

public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Evaluation on simplices of the degree-one Eilenberg–MacLane space

For the cup-power comparison in HTT Warning 7.2.2.31, a simplex fixed by a
noninjective endomorphism contributes zero to every normalized cocycle.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Identity evaluations on the source's `k`-simplices determine the map. -/
theorem one_eval_ext {k : ℕ} (f g : EM 1 ⟶ EM k)
    (h : ∀ x : (EM 1) _⦋k⦌, (f.app _ x).1.1 (𝟙 _) = (g.app _ x).1.1 (𝟙 _)) : f = g :=
  emEval_ext h

/-- A noninjective endomorphism fixing the simplex forces its evaluation to vanish. -/
theorem one_eval_zero {k : ℕ} (f : EM 1 ⟶ EM k) (x : (EM 1) _⦋k⦌)
    (θ : ⦋k⦌ ⟶ ⦋k⦌) (hn : ¬ Function.Injective θ.toOrderHom)
    (he : (EM 1).map θ.op x = x) : (f.app _ x).1.1 (𝟙 _) = 0 := by
  rw [← he, f.naturality_apply]
  change (f.app _ x).1.1 (𝟙 _ ≫ θ) = 0
  rw [Category.id_comp]
  exact (f.app _ x).1.2 θ (mt SimplexCategory.mono_iff_injective.mp hn)

end HigherToposTheory.WielandTower
