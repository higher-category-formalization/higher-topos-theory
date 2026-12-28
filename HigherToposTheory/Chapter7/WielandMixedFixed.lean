module

public import HigherToposTheory.Chapter7.WielandMixedFlip
import HigherToposTheory.Chapter7.WielandMergedEdge

/-!
# Fixed interior faces of complementary words

For HTT Warning 7.2.2.31, a fixed adjacent swap forces both words to have
a zero edge at the same position after taking the interior face.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Equal adjacent letters cancel in both colours at the omitted vertex. -/
theorem mixed_fixed_edges {m p : ℕ} (s : Placement m p) (i : Fin m)
    (h : moveLetters (Equiv.swap i.castSucc i.succ) s = s) :
    (mixedFace (s, i.castSucc.succ)).1.1.1 (SimplexCategory.mkOfSucc i) = 0 ∧
    (mixedFace (s, i.castSucc.succ)).2.1.1 (SimplexCategory.mkOfSucc i) = 0 := by
  have hm : i.castSucc ∈ s.val ↔ i.succ ∈ s.val := by
    calc
      _ ↔ i.castSucc ∈ (moveLetters (Equiv.swap i.castSucc i.succ) s).val := by rw [h]
      _ ↔ _ := by simp only [moveLetters, Finset.mem_map_equiv, Equiv.symm_swap,
        Equiv.swap_apply_left]
  have cancel (x y : ZMod 2) :
      ((EM 1).map (SimplexCategory.δ i.castSucc.succ).op
        (edgeWord (fun j => if j ∈ s.val then x else y))).1.1 (SimplexCategory.mkOfSucc i) = 0 := by
    rw [merged_edge]
    simp only [hm, CharTwo.add_self_eq_zero]
  exact ⟨cancel 1 0, cancel 0 1⟩

end HigherToposTheory.WielandTower
