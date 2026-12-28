module

public import HigherToposTheory.Chapter7.WielandNormalizedCochain

/-!
# Vanishing of normalized cochain evaluations

In the mixed test for HTT Warning 7.2.2.31, a face fixed by a noninjective
endomorphism contributes zero to the boundary sum.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open CategoryTheory SSet Simplicial SimplicialEilenbergMacLane

/-- A normalized cochain vanishes on any simplex fixed by a noninjective endomorphism. -/
theorem normalized_evaluate {X : SSet.{0}} {m : ℕ} (c : X ⟶ cochains (ZMod 2) m)
    (y : X _⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋m⦌) (hn : ¬ Function.Injective θ.toOrderHom)
    (he : X.map θ.op y = y) : (c.app _ y).1 (𝟙 _) = 0 := by
  rw [← he]
  exact (ncEquiv X m c).property _ y θ (mt SimplexCategory.mono_iff_injective.mp hn)

end HigherToposTheory.WielandTower
