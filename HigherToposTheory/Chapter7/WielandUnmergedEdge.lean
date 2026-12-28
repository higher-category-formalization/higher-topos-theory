module

public import HigherToposTheory.Chapter7.WielandMixedFlip

/-!
# Unmerged edges of an interior face

For the face pairing in HTT Warning 7.2.2.31, deleting an interior vertex
preserves the letters before the merged edge and shifts later letters left.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Away from the merge at `i`, the face reads a single letter of the original word. -/
theorem unmerged_edge {m : ℕ} (a : Fin (m+1) → ZMod 2) (i j : Fin m) (hne : j ≠ i) :
    ((EM 1).map (SimplexCategory.δ i.castSucc.succ).op (edgeWord a)).1.1
      (SimplexCategory.mkOfSucc j) = if j < i then a j.castSucc else a j.succ := by
  change (edgeWord a).1.1 (SimplexCategory.mkOfSucc j ≫ SimplexCategory.δ i.castSucc.succ) = _
  rcases lt_or_gt_of_ne hne with h | h
  · have hl : j.succ.castSucc < i.castSucc.succ := Nat.succ_lt_succ h
    rw [SimplexCategory.mkOfSucc_δ_lt hl, edgeWord_edge, ite_eq_left h]
  · have hr : i.castSucc.succ < j.succ.castSucc := Nat.succ_lt_succ h
    rw [SimplexCategory.mkOfSucc_δ_gt hr, edgeWord_edge, ite_eq_right (not_lt_of_gt h)]

end HigherToposTheory.WielandTower
