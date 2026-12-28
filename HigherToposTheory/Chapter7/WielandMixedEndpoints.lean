module

public import HigherToposTheory.Chapter7.WielandMixedFlip
import HigherToposTheory.Chapter7.WielandOneSpine

/-!
# Endpoint faces of complementary words

For HTT Warning 7.2.2.31, moving the first letter to the end identifies
the first face of a mixed simplex with the last face of its rotation.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Deleting the last vertex after rotation drops the original first letter
in both complementary words. -/
theorem mixed_endpoints {m p : ℕ} (s : Placement m p) :
    mixedFace (moveLetters (finRotate (m+1)).symm s, Fin.last (m+1)) = mixedFace (s, 0) := by
  have words (a b : Fin (m+1) → ZMod 2) (h : ∀ i : Fin m, a i.castSucc = b i.succ) :
      (EM 1).map (SimplexCategory.δ (Fin.last (m+1))).op (edgeWord a) =
        (EM 1).map (SimplexCategory.δ (0 : Fin (m+2))).op (edgeWord b) := by
    apply one_spine_ext
    intro i
    change (edgeWord a).1.1 (SimplexCategory.mkOfSucc i ≫ SimplexCategory.δ (Fin.last (m+1))) =
      (edgeWord b).1.1 (SimplexCategory.mkOfSucc i ≫ SimplexCategory.δ 0)
    rw [SimplexCategory.mkOfSucc_δ_lt (Fin.castSucc_lt_last i.succ),
      SimplexCategory.mkOfSucc_δ_gt (i := i) (j := 0) (by simp),
      edgeWord_edge, edgeWord_edge, h]
  have mem (i : Fin m) :
      i.castSucc ∈ (moveLetters (finRotate (m+1)).symm s).val ↔ i.succ ∈ s.val := by
    have rot : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simp only [moveLetters, Finset.mem_map_equiv, Equiv.symm_symm, rot]
  apply Prod.ext
  · apply words
    intro i
    simp only [mem]
  · apply words
    intro i
    simp only [mem]

end HigherToposTheory.WielandTower
