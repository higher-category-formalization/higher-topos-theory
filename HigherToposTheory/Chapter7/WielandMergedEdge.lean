module

public import HigherToposTheory.Chapter7.WielandMixedFlip
import HigherToposTheory.Chapter7.WielandOneTriangle

/-!
# The merged edge of an interior face

For HTT Warning 7.2.2.31, skipping a vertex adds the two adjacent letters.
This sum is unchanged when the letters are exchanged.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The edge crossing the omitted vertex reads the sum of the adjacent letters. -/
theorem merged_edge {m : ℕ} (a : Fin (m+1) → ZMod 2) (i : Fin m) :
    ((EM 1).map (SimplexCategory.δ i.castSucc.succ).op (edgeWord a)).1.1
      (SimplexCategory.mkOfSucc i) = a i.castSucc + a i.succ := by
  change (edgeWord a).1.1 (SimplexCategory.mkOfSucc i ≫
    SimplexCategory.δ i.castSucc.succ) = _
  rw [SimplexCategory.mkOfSucc_δ_eq (i := i) (j := i.castSucc.succ) rfl]
  exact (one_triangle (edgeWord a) i.castSucc.castSucc i.castSucc.succ i.succ.succ
    i.castSucc.castSucc_le_succ i.succ.castSucc_le_succ).trans
      (congrArg₂ (· + ·) (edgeWord_edge a i.castSucc) (edgeWord_edge a i.succ))

end HigherToposTheory.WielandTower
