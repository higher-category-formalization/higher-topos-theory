module

import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.WielandScalarFactor
import all HigherToposTheory.Chapter7.WielandScalarNorm
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Vanishing of the interior faces of the alternating cup product
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane CategoryTheory.Limits

/-- Both alternating inputs see only vertex parity, so the interior face can
be replaced by a degenerate simplex on which the normalized cup vanishes. -/
private lemma interior (p i s t : ℕ) (h : s+t = p+i) (x y : ZMod 2) (j : Fin (p+2))
    (h0 : j ≠ 0) (hl : j ≠ Fin.last (p+1)) :
    cupKFun (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y) (SimplexCategory.δ j) = 0 := by
  obtain ⟨f, hf, he⟩ := factor p j h0 hl
  have pull (r : ℕ) (z : ZMod 2) :
      (fun α : ⦋r⦌ ⟶ ⦋p⦌ ↦ alt (p+1) r z (α ≫ SimplexCategory.δ j)) =
      (fun α ↦ alt p r z (α ≫ f)) := by
    funext α
    simp only [alt, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, he]
  rw [← Category.id_comp (SimplexCategory.δ j), ← cupKFun_comp, pull, pull,
    cupKFun_comp, Category.id_comp]
  exact isNormalized_cupKFun h (alt_norm p s x) (alt_norm p t y) f hf

end HigherToposTheory.WielandTower.ShuffleWeight
