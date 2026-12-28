module

public import HigherToposTheory.Chapter7.WielandMixedFlip
import HigherToposTheory.Chapter7.WielandMergedEdge
import HigherToposTheory.Chapter7.WielandUnmergedEdge
import HigherToposTheory.Chapter7.WielandOneSpine

/-!
# Interior faces of complementary words

For HTT Warning 7.2.2.31, exchanging the letters on either side of the
omitted vertex preserves their sum in each coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Swapping adjacent letters preserves the face that merges them. -/
theorem mixed_interior {m p : ℕ} (s : Placement m p) (i : Fin m) :
    mixedFace (moveLetters (Equiv.swap i.castSucc i.succ) s, i.castSucc.succ) =
      mixedFace (s, i.castSucc.succ) := by
  have face (a b : Fin (m+1) → ZMod 2) (hb : b = a ∘ Equiv.swap i.castSucc i.succ) :
      (EM 1).map (SimplexCategory.δ i.castSucc.succ).op (edgeWord b) =
        (EM 1).map (SimplexCategory.δ i.castSucc.succ).op (edgeWord a) := by
    apply one_spine_ext
    intro j
    by_cases h : j = i
    · subst j
      rw [merged_edge, merged_edge, hb, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    · rw [unmerged_edge b i j h, unmerged_edge a i j h, hb]
      rcases lt_or_gt_of_ne h with hj | hj
      · have hl : j.castSucc < i.castSucc := hj
        rw [ite_eq_left hj, ite_eq_left hj, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hl.ne (hl.trans i.castSucc_lt_succ).ne]
      · have hr : i.succ < j.succ := Nat.succ_lt_succ hj
        rw [ite_eq_right hj.not_gt, ite_eq_right hj.not_gt, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (i.castSucc_lt_succ.trans hr).ne' hr.ne']
  apply Prod.ext <;> apply face <;> funext j <;>
    simp only [moveLetters, Finset.mem_map_equiv, Equiv.symm_swap, Function.comp_apply]

end HigherToposTheory.WielandTower
